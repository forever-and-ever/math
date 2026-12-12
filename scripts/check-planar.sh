#!/usr/bin/env bash
# The planar compiler is pinned to Lean 4.31, independently of the main project.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
revision=aada88d44685f75d360fd2ca273563d97ab354d2
cache=${XDG_CACHE_HOME:-$HOME/.cache}/math-planar
[[ ! -d /data/main/lean-cache ]] || cache=/data/main/lean-cache/planar-mortality
upstream=${PLANAR_COMPANION:-$cache/$revision}
export ELAN_HOME=${ELAN_HOME:-$HOME/.local/share/elan}
if [[ ! -d "$upstream" ]]; then
  mkdir -p -- "$(dirname -- "$upstream")"
  git clone https://github.com/j49liu/matrix_mortality_lean.git "$upstream"
  git -C "$upstream" checkout --detach "$revision"
fi
[[ "$(git -C "$upstream" rev-parse HEAD)" == "$revision" &&
   -z "$(git -C "$upstream" status --porcelain)" ]] || {
  echo 'Expected an unmodified, pinned planar compiler' >&2; exit 1;
}
shared=(Base)
frontier=(Pipe Flow Wire Bounds Series Leading Events Region Tickets Children Census
  Attack Circuit History Assemble Spells Guard Block Scan Tone Drain Transfer Active
  Corrupt Surplus Plain Revolution Reader Crossing Quote Choosing Replay Prologue Fifths
  Sixth Ribbon Pulse BoundaryLine Charge Echo Dispatch Synchronize Lookup Stencil
  Interpreter Drum Cards Machine Packet Control March Arcs Unwind Engrave Deliver
  Program Seal Flywheel Mark Tariff Impact Descent DecodeDrum EncodeDrum DrumEnd)
archive=(Seed Blocks Tape Live Boundary Address ROM Filter Store StoreSound StoreComplete Frame Prune Book Cycles Endpoint
  Network Layout Arithmetic Trace Routine Decode Encode Undecidable Small ReadMask EmitMask
  SmallArithmetic FastDispatch SmallMachine SmallBridge SmallEnd WordPath Splice SpliceRun SpliceEnd)
modules=("${shared[@]}")
case ${1:-all} in
  all) modules+=("${frontier[@]}" Frontier parsers "${archive[@]}" Archive) ;;
  frontier) modules+=("${frontier[@]}" Frontier) ;;
  archive) modules+=(parsers "${archive[@]}" Archive) ;;
  *) echo 'usage: scripts/check-planar.sh [frontier|archive|all]' >&2; exit 2 ;;
esac
bash "$root/scripts/check-proof-sources.sh" "$root"/planar/{Planar/,}*.lean
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/Planar" "$out/Verification" "$out/PortParser"
cd "$upstream"
# Dispatch through elan, not the parent Lake process's sysroot.
unset LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN
lakecmd=(lake "+$(cat lean-toolchain)")
if [[ ! -f .lake/build/lib/lean/Mortality/PaperTheorem.olean ]]; then
  "${lakecmd[@]}" exe cache get
fi
"${lakecmd[@]}" build Mortality.PaperTheorem
# One process environment for the entire replay; no packages are copied or relinked.
"${lakecmd[@]}" env bash -eu -c '
  root=$1 out=$2; shift 2
  export LEAN_PATH="$out:$LEAN_PATH"
  opts=(-DautoImplicit=false -DwarningAsError=true)
  lean "${opts[@]}" --root="$root" -o "$out/Verification/Audit.olean" "$root/Verification/Audit.lean"
  for mod; do
    case $mod in
      parsers)
        for parser in GlobalOddHalving GlobalTernaryDivision GlobalContractions; do
          # Re-elaborate exactly the pinned parser proof in a sibling namespace.
          # Its finite-word lemma is private upstream; only that interface is exposed.
          # No upstream source or generated derivative is distributed with this repository.
          sed -e "s/namespace Mortality.Compiler.$parser$/namespace Mortality.Compiler.Port$parser/" \
            -e "s/end Mortality.Compiler.$parser$/end Mortality.Compiler.Port$parser/" \
            -e "s/^private theorem localOddHalvingWord_forced_to_endpoint$/theorem localOddHalvingWord_forced_to_endpoint/" \
            -e "s/^private theorem localTernaryWord_unique$/theorem localTernaryWord_unique/" \
            -e "s/^private theorem localContractTwoWord_unique$/theorem localContractTwoWord_unique/" \
            -e "s/^private theorem localContractThreeWord_unique$/theorem localContractThreeWord_unique/" \
            "Mortality/Compiler/$parser.lean" > "$out/PortParser/$parser.lean"
          lean "${opts[@]}" --root="$out" -o "$out/PortParser/$parser.olean" "$out/PortParser/$parser.lean"
        done
        ;;
      Frontier|Archive)
        lean "${opts[@]}" "$root/planar/$mod.lean" > "$out/$mod.txt" || {
          cat "$out/$mod.txt" >&2; exit 1;
        }
        diff -u "$root/planar/$mod.txt" "$out/$mod.txt"
        ;;
      *)
        lean "${opts[@]}" --root="$root/planar" -o "$out/Planar/$mod.olean" "$root/planar/Planar/$mod.lean"
        ;;
    esac
  done
' -- "$root" "$out" "${modules[@]}"
