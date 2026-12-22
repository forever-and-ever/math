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
reader=()
if [[ ${1:-all} != archive ]]; then
  # Lake reports the transitive imports in dependency order. Re-elaborate
  # only project modules; mathlib belongs to the pinned companion.
  imports=$(cd -- "$root" && lake -q query +Verification.Table:transImports)
  while read -r mod; do
    [[ $mod == MatrixMortality.* ]] && reader+=("$mod")
  done <<< "$imports"
  paths=()
  for mod in "${reader[@]}"; do
    [[ $mod =~ ^MatrixMortality(\.[A-Za-z0-9_]+)+$ ]] || exit 1
    paths+=("$root/${mod//./\/}.lean")
  done
  bash "$root/scripts/check-proof-sources.sh" "${paths[@]}"
fi
frontier=(LocalRing Radix Optics Shadows Blend Alphabet Gains Net Windows Sight Image
  Exclusion ParserSoundness Spelling Wire Sidon Pad Masks Fields Etch Shade Paint
  FrameCode Aperture Taps Words Footage Stripe Straight Passage Corridor Engrave
  Channel Mirror Prism Projective Operators Bounds Series Leading Mass Funding Ratios
  Cargo Crossbar ScanLoad Sweep LoadPath Dials Current CopyDial Tick ControlWords
  Signal ReturnWord Rotate Stroke Light Wins Raw Seal Flywheel Mark Impact Descent Reap
  Carry Events Region Tickets Splits Children Census ExactDivisions Tracks Fold Faces
  Motor Link Pulse Gap Margin GeometricSum ReflectionStep Reader Tail Jam Noise LiftOff
  Timer Invoice Opening Inverse Route Return Trades Lift Mesh ShuttleEnd
  RelayMass RelayLook RelayBlast RelayDivision RelayDefect RelaySpill RelayCharge
  RelayClash RelayRise RelayRead RelayScore RelayMatch RelayFocus RelayPlay RelaySing
  RelayLanguage RelayWheel RelayRails RelayExpand RelayBinary RelayCover
  RelayWord RelayStrike RelayTrim RelaySubset RelayEnd
  Tagged CuspKeys CuspWash CuspTurn CuspLoad CuspLanguage CuspEnd
  "${reader[@]}" RelayTick RelayTerminal RelayRig RelaySites RelayOrders RelayPhysical RelayPhrases
  RelayBeam RelayPanel RelayDocket RelayLeaves RelayPatrol RelayFare RelaySplice RelayShade
  RelayHood RelayAtom RelayChase RelaySocket RelaySettled RelayReceipt RelayBill RelayConvoy
  RelayLedger RelayDrawing RelayLattice RelayCarry RelayExpense RelayVerse RelaySplit
  RelayPurse RelayRack RelayFunding RelayVacuum RelayCurtain RelayDebit RelayWatch
  RelayQuarry RelayLocal RelayCadence RelayReel RelayIsolation RelayArrange RelayPlan RelayFiring
  RelayPredictions RelaySeam RelayStripe RelayLabel RelayUnite RelayCard RelayRecord RelayFlow
  RelayDriver RelayPace RelayColumns RelayPosts RelayImpulse RelayChallenge RelayTap RelayBulb
  RelayWire RelayVote RelayVotes RelayCoupling RelayIsolate RelayRow RelayExtend RelayTrial
  RelayShifted RelaySpur RelaySources RelayCircuit
  RelayCompass RelayDrift RelayDebts RelayAisle RelayAngles RelayCompassRose
  RelayClearance RelayTaps RelayRoute RelaySpray RelayLateral RelayDeflect
  RelayTrajectory RelaySalvo RelayPacking RelayLevy RelayWave RelayAccount RelayScatter
  RelayWake RelayTall RelayHue RelayContrast RelayAtlas RelayFlood RelayDrench
  RelayInterlock
  RelayWeigh RelayFreight RelayFlotilla RelayLoom RelayMarches RelayHarvest RelayMount
  RelayCaravan RelayOutlay RelayWakeLine RelayDuplex RelaySundry RelayNetting RelayFlare
  RelayAfterglow RelayEpitome RelayTile RelayLacquer RelayGird RelaySlice RelayCoffer
  RelayInlay RelayFrameLine RelayCarpet RelayRepeat RelayRestrict RelayImpacts
  RelayOverhang RelayDry RelayStencil RelayRemit RelayTender RelayEtching RelayHammer
  RelayCasting
  RelayRetention RelayForetell RelayPerdure RelayBackwash RelayUnderwrite RelayBank
  RelaySwitchyard RelayJolt RelayProposal RelayCeiling RelayRatchet RelayOverrun
  RelayFuse RelayBooth RelayEscutcheon RelayFinance RelayClosing RelayNest RelayArrears
  RelayShear RelayTails RelayVault RelayDefray RelayBounty RelayDepth RelayLintel
  RelaySoffit RelayParapet RelaySolvency RelayDrawdown RelayCrossing RelayHarbor
  RelayCrosshair RelayMirror RelayParallax RelayAcquittal RelayAttenuation RelayLatency
  RelayScrutiny
  RelayTimebase RelayTally RelayBeforehand RelayToll RelayLaunchpad RelayTimecard
  RelayTranscribe RelaySuccession RelayBalanceDue RelayMidway RelaySentry RelayIncline
  RelayCadenceGate RelayOddExit RelayRequiem RelayMistaken RelayStride RelaySentinel
  RelayAccord RelayDivisors RelayFraction RelayCalculus RelayEvidence RelayBundle
  RelayChoice RelayTariffs RelayInventory RelayTerms RelayLocalTest RelayModel
  RelayPinion RelayQuotation
  RelayAffines RelayTripwire RelayBackstop RelayClue RelayRanks RelayTree RelayTestimony
  RelayInspectors RelayValidation RelayPrune RelaySeats RelayProgression RelayOrdersTest
  RelaySuccessor RelayGateTest RelayEntrances RelayPatrolTest RelayStrokes RelayPayments
  RelayReceivable RelayDues RelaySearch RelaySelector RelayDials RelayEntries RelayScales
  RelayEmit RelayMortality RelayDictionary RelayCorners RelayProducts RelayFrontier
  RelayTable)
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
mkdir -p "$out/MatrixMortality" "$out/Planar" "$out/Verification" "$out/PortParser"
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
      MatrixMortality.*)
        src=${mod//./\/}
        mkdir -p "$out/${src%/*}"
        lean "${opts[@]}" --root="$root" -o "$out/$src.olean" "$root/$src.lean"
        ;;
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
