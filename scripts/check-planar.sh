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
modules=(Seed Blocks Address Tape Live Boundary ROM Filter Store StoreSound StoreComplete Frame
  Prune Book Cycles Endpoint Network Layout Arithmetic Trace Routine Decode Encode Undecidable
  Small ReadMask EmitMask SmallArithmetic FastDispatch SmallMachine SmallBridge SmallEnd
  WordPath Splice SpliceRun SpliceEnd)
sources=()
for mod in "${modules[@]}"; do sources+=("$root/planar/Planar/$mod.lean"); done
bash "$root/scripts/check-proof-sources.sh" "${sources[@]}" "$root/planar/Audit.lean"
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
  for mod in GlobalOddHalving GlobalTernaryDivision GlobalContractions; do
    # Re-elaborate exactly the pinned parser proof in a sibling namespace.
    # Its finite-word lemma is private upstream; only that interface is exposed.
    # No upstream source or generated derivative is distributed with this repository.
    sed -e "s/namespace Mortality.Compiler.$mod$/namespace Mortality.Compiler.Port$mod/" \
      -e "s/end Mortality.Compiler.$mod$/end Mortality.Compiler.Port$mod/" \
      -e "s/^private theorem localOddHalvingWord_forced_to_endpoint$/theorem localOddHalvingWord_forced_to_endpoint/" \
      -e "s/^private theorem localTernaryWord_unique$/theorem localTernaryWord_unique/" \
      -e "s/^private theorem localContractTwoWord_unique$/theorem localContractTwoWord_unique/" \
      -e "s/^private theorem localContractThreeWord_unique$/theorem localContractThreeWord_unique/" \
      "Mortality/Compiler/$mod.lean" > "$out/PortParser/$mod.lean"
    lean "${opts[@]}" --root="$out" -o "$out/PortParser/$mod.olean" "$out/PortParser/$mod.lean"
  done
  for mod; do
    lean "${opts[@]}" --root="$root/planar" -o "$out/Planar/$mod.olean" "$root/planar/Planar/$mod.lean"
  done
  lean "${opts[@]}" "$root/planar/Audit.lean" > "$out/axioms" || { cat "$out/axioms" >&2; exit 1; }
  diff -u "$root/planar/axioms.txt" "$out/axioms"
' -- "$root" "$out" "${modules[@]}"
