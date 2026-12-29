# Formal Verification

## The three-dimensional pair

[RelayMortality](planar/Planar/RelayMortality.lean) proves
[undecidability for two integer 3 × 3 matrices](m3_2.html#result).
`Planar.Relay.Search.reduction` maps a program to a pair of ranks three
and two by one total computable function. Halting at zero is equivalent
to a nonempty zero product, without any restriction on the word.
`mixed_undecidable` excludes even predicates required to be correct
only under that rank promise.

- [ReturnHinge](MatrixMortality/ReturnHinge.lean) computes the determinant,
  rank of the cut, first four waits and the scalar criterion
  `Hinge.mortal_iff`. [ReturnFamily](MatrixMortality/ReturnFamily.lean)
  allows any permutation selecting the rank-one return.
- [ReturnMachine](MatrixMortality/ReturnMachine.lean) gives the all-word
  criterion `Dial.Fit.mortal` for the rational device. Its paths retain the
  actual matrix action at every long wait. [ReturnCone](MatrixMortality/ReturnCone.lean)
  proves the uniform real bound; [ReturnTail](MatrixMortality/ReturnTail.lean)
  and [ReturnFault](MatrixMortality/ReturnFault.lean) give the local error
  and its visibility. [ReturnPrime](MatrixMortality/ReturnPrime.lean) realizes
  the requisite local arithmetic at an odd prime.
- [ReturnSpelling](MatrixMortality/ReturnSpelling.lean) checks the finite
  prefix census (`checked`) and three trapped preimages
  (`blocked_preimages`). [ReturnDigits](MatrixMortality/ReturnDigits.lean)
  proves `Ready.census`: every actual path at a five-digit read with the
  stated bounds has an ordinary first word or one of the listed gate
  signatures. [ReturnTrap](MatrixMortality/ReturnTrap.lean) excludes
  both forms of the zero-constant preimage window.
- [ReturnRealize](MatrixMortality/ReturnRealize.lean) proves the full
  [parsing lemma](m3_2.html#parsing) as `Reader.read_iff`.
  [ReturnParser](MatrixMortality/ReturnParser.lean) gives the strict
  decrease in physical length for every continuation. This includes
  the [preimage calculations](MatrixMortality/ReturnImages.lean) and
  [all five exclusions](MatrixMortality/ReturnExclusions.lean).
  [ReturnBudget](MatrixMortality/ReturnBudget.lean) sets the two scales
  from bounds on the five digits, their quotient and the Taylor errors.
- [ReturnWall](MatrixMortality/ReturnWall.lean) excludes stray writes before
  a guard. [ReturnStation](MatrixMortality/ReturnStation.lean) checks
  isolated fields, marker pairs and optional activations.
  [ReturnBoundary](MatrixMortality/ReturnBoundary.lean) forces the
  compulsory write or the gate. [Cover.follow](MatrixMortality/ReturnCover.lean)
  rules out every other exit from a certified region. The certificate
  branches on **both** outcomes of each optional activation.
- [HeptagonalRelay](MatrixMortality/HeptagonalRelay.lean) proves
  `Packet.route` for all six packets and computes the storage bits and
  complete correction trains on all three tracks. `Packet.transfer` and
  `Packet.placement` check their values, positions and uniqueness of bits.
  [RelayRoutes](MatrixMortality/RelayRoutes.lean) derives the rational
  responses, including the end pin and periodic origin.
  [RelayPlate](MatrixMortality/RelayPlate.lean) and
  [RelayReader](MatrixMortality/RelayReader.lean) derive the parser
  bounds from tap and background bounds.
- [RelayLook](planar/Planar/RelayLook.lean) specifies the observations
  required of a cursor. [RelayDivision](planar/Planar/RelayDivision.lean)
  derives the off-register event law and applies the 141-instruction
  certificate. [RelaySpill](planar/Planar/RelaySpill.lean) excludes
  extra reflections in loads and timers; [RelayRise](planar/Planar/RelayRise.lean)
  forces exactly one extra in an increase, even on the initial progression.
  [Lens.halts](planar/Planar/RelayRead.lean) proves that a successful
  launch under these observation laws implies halting.
- [RelayScore](planar/Planar/RelayScore.lean) specifies the exact signed
  pulse paths with the input in the terminal column.
  [RelaySing](planar/Planar/RelaySing.lean) gives exact-column completeness
  and projective soundness (`sing`, `score`) against
  [Scale.exact_input](planar/Planar/Carry.lean).
- [RelayTick](planar/Planar/RelayTick.lean) synchronizes the two clocks.
  [RelayTerminal](planar/Planar/RelayTerminal.lean) rules out a false finish:
  the pole has a nonzero term between ticks. The
  [conditional reduction](planar/Planar/RelayPhrases.lean) `Planar.Relay.physical`
  equates mortality of the rational pair to `U2Halts` given two layout
  certificates. [Layout](planar/Planar/RelaySites.lean) covers all
  choices up to the first pulse or earlier gate. [Casting](planar/Planar/RelayPhrases.lean)
  requires an [exact balance](MatrixMortality/ReturnScore.lean) for
  launch, finish and each legal segment.
- [RelaySplice](planar/Planar/RelaySplice.lean) proves the same equivalence
  from **two finite tables**: [Patrol](planar/Planar/RelayLeaves.lean)
  examines a tick with one free affine parameter, and
  [Funding](planar/Planar/RelayFare.lean) pays for each successor from a
  set of possible predecessors. [RelayLocal](planar/Planar/RelayLocal.lean)
  proves the converse for one-tick simulations with finitely many slopes
  and a prime-power radix numerator. The [payment equivalence](planar/Planar/RelayFunding.lean)
  needs only the two-sided [carry bound](planar/Planar/RelayCarry.lean),
  not the prime-power condition.
- [Drawing.build](planar/Planar/RelayDrawing.lean) supplies both scales
  for integer tap and background lists. [Exhibition.panel](planar/Planar/RelaySocket.lean)
  compiles the socket branches of a settled frame. The
  [digit equality](planar/Planar/RelaySettled.lean) includes failed rows;
  [Window.receipt](planar/Planar/RelayReceipt.lean) gives the strokes on
  passing rows. [Ledger.payment](planar/Planar/RelayLedger.lean) combines
  the train, packet, end and periodic identities: two signed sums over
  the actual writes and displayed fields suffice for a balance.
- [Reel.arrange](planar/Planar/RelayArrange.lean) gives a labelled reel
  for each legal phrase. [Plan.sum](planar/Planar/RelayPredictions.lean)
  recovers the exact forecast, including launch and finish.
  [Plan.unite](planar/Planar/RelayUnite.lean) joins legal plans at
  matching clock labels. [Plan.Flow.advance](planar/Planar/RelayFlow.lean)
  allows a change of plan without changing earlier records or the
  bounded view in either direction. [RelayColumns](planar/Planar/RelayColumns.lean)
  and [RelayImpulse](planar/Planar/RelayImpulse.lean) prove that every
  requested source frame lies in the active part of the finite graph.
- [Trial.circuit](planar/Planar/RelayCircuit.lean) characterizes the
  prefixes of the resulting grids of Boolean choices by the private
  field sums and the two challenge tests. It quantifies over every
  setting of the switches. The [shifted checks](planar/Planar/RelayShifted.lean)
  leave bits in legal grids, and [RelaySources](planar/Planar/RelaySources.lean)
  checks that each private test has distinct sources. These sums
  describe their intended inputs, before adding the responses of
  the same taps to other sites.
- [Angles.injective](planar/Planar/RelayAngles.lean) separates the
  offsets modulo a frame, using integer cells.
  [Angles.landing](planar/Planar/RelayRoute.lean) and
  [Angles.fast_eq](planar/Planar/RelayDrench.lean) give the contribution of
  every fast tap firing on every site, including off-target deliveries.
  [Plan.legible](planar/Planar/RelayContrast.lean) proves that after
  adding the prescribed slow terms all fields of a legal plan are bits.
  [Angles.interlock](planar/Planar/RelayInterlock.lean) extends the
  certified prefix after an arbitrary change of switches in the current
  row passes the private and challenge tests. The fields tested are
  those of a reference plan adjusted by the difference of the two
  physical fast responses.
- [RelayEtching](planar/Planar/RelayEtching.lean) specifies an integer
  drawing for each input. [RelayHammer](planar/Planar/RelayHammer.lean)
  evaluates its signed tap list. [Mounted.activations](planar/Planar/RelayRemit.lean)
  and [Mounted.printed](planar/Planar/RelayTender.lean) establish the
  two ledger equalities for the actual protected windows, including
  the end write and the last marker. The
  [spelling direction](planar/Planar/RelayCasting.lean) is unconditional:
  above the stated input threshold, for every requested numerical
  allowance there is a physical reader with a finite funding table.
  Every legal phrase has an exact spelling on that same reader.
- [RelayDefray](planar/Planar/RelayDefray.lean) evaluates the net change
  in a proposed row. The remaining part of every write is delayed past
  the cut, even when tests fail. [RelayDrawdown](planar/Planar/RelayDrawdown.lean)
  pays for the exact affine remainder on every such branch. At the
  [two comparisons](planar/Planar/RelayMirror.lean) the two tracks force
  both signed discrepancies to vanish. With the stated bounds on
  untested data, [RelayScrutiny](planar/Planar/RelayScrutiny.lean) thus
  gives a panel for one frame: its continuation need only handle
  retained legal plans at the next cut. [RelayHarbor](planar/Planar/RelayHarbor.lean)
  handles a final marker with the specified affine residual.
- [RelaySentinel](planar/Planar/RelaySentinel.lean) checks every tick of
  the unrestricted watch. [RelayAccord](planar/Planar/RelayAccord.lean)
  constructs **both tables on the same reader**. For each input the
  rational pair is mortal exactly when the source machine halts
  (`Drawing.Built.exact_run`). The [candidate family](planar/Planar/RelayQuotation.lean)
  has primitive-recursive numerical data, including the localization
  test. [RelayChoice](planar/Planar/RelayChoice.lean) supplies computable
  selection for a total relation with checkable evidence.
- [RelayTree](planar/Planar/RelayTree.lean) and
  [RelayValidation](planar/Planar/RelayValidation.lean) replace each
  inductive panel with a finite proof list. References in a list must
  strictly decrease the recorded height. [RelayPrune](planar/Planar/RelayPrune.lean)
  restricts both tables to a finite control set. The verifier checks
  every digit, branch and supplied payment word.
- [RelaySearch](planar/Planar/RelaySearch.lean) proves that the conjunction
  of the table tests has primitive-recursively checkable evidence.
  [RelaySelector](planar/Planar/RelaySelector.lean) searches the parameters
  and the evidence together. [RelayEmit](planar/Planar/RelayEmit.lean)
  computes the entries of the resulting pair, clearing the denominators
  independently without changing either rank or the zero-product test.

## The classification

[RelayDictionary](planar/Planar/RelayDictionary.lean) translates the planar
compiler's application-order words by reversing the labels.
[RelayCorners](planar/Planar/RelayCorners.lean) combines both lower bounds
in the same `MortalityProblem d k` encoding and pads both parameters.
[RelayProducts](planar/Planar/RelayProducts.lean) checks a proposed nonempty
word by a primitive-recursive fold. [RelayFrontier](planar/Planar/RelayFrontier.lean)
proves recursive enumerability for every size and many-one completeness for
all sizes above either lower bound. [RelayTable](planar/Planar/RelayTable.lean)
proves `mortality_table`: for positive parameters except (2,3), computability
is equivalent to dimension one, a single generator or the planar pair.
The [reviewed dependencies](planar/Frontier.txt) use only propositional
extensionality, classical choice and quotient soundness.

Astra 6.3, elicited by @eternalism_4eva.

## Planar register and runs

[Pair.free](MatrixMortality/RunBarrier.lean) proves that the two nonnegative
matrices in [the run obstruction](audits/planar-run-barrier.md) join every
pair of specified register lines. [Pair.obstruction](MatrixMortality/RunBarrier.lean)
proves equal speeds for an infinite family of incidences with a common
exponent. It uses [kernel propagation](MatrixMortality/RunKernel.lean),
[polynomial width](MatrixMortality/RunSpeed.lean) and the
[actual block powers](MatrixMortality/RunDrum.lean).
The passage to independently varying runs via the unit equation theorem
is an ordinary mathematical proof.
Astra 6.3, elicited by @eternalism_4eva.

[ReturnClosure](MatrixMortality/ReturnClosure.lean) checks the
pole separation along arbitrary words at a failing prime, the
rank-one cyclic trace calculation and the perturbation of a simple
trace zero. The [simultaneous closure theorem](audits/affine-prime-closure.md)
and its real interval consequence are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[ClockPath.Path.bound](MatrixMortality/ClockPath.lean) proves the
no-cancellation estimate for [two independent counters](audits/two-counter-clocks.md).
In two-row polynomial matrices with uniform column degrees and both
diagonal entries present, no tie over a nonempty interval implies that
each allowed path bounds the degree of its product entry from below.
The grid extraction, Laurent argument and splicing theorem are ordinary
mathematics. Astra 6.3, elicited by @eternalism_4eva.

[ClockMesh.Step](MatrixMortality/ClockMesh.lean) checks the degree
and row-spacing implications used in the [semilinearity theorem](audits/clock-programs.md).
This includes propagation of the highest coefficient under the
no-drop hypothesis and rigidity at spacing zero.
[BlindClocks](MatrixMortality/BlindClocks.lean) eliminates vertices
with semilinear edge weights, bounds additive costs in a projection
fibre and proves [semilinearity and short word realization](audits/blind-clocks.md)
for the diagonal components without intermediate tests.
For the [convexity test](audits/convex-clock.md),
[ConvexClock](MatrixMortality/ConvexClock.lean) proves that
both off-diagonal coefficients vanish and that the top and bottom
rows have support at one and zero respectively in the normalized
finite coefficient system. It checks the exact mark test with one
concave exit. The program reduction to those equations, application
to the switch, path argument and machine simulation are paper proofs.
[ClockVolley](MatrixMortality/ClockVolley.lean) proves the row
identity for arbitrary stamp words, the two comparisons for the
independent 3/2 and 8/3 schedules from their normalized equations,
the three shear implementations and the three spellings of a
double tick. The [forbidden factors proof](audits/clock-volley.md)
includes the normalization, successful schedules, simulation and
exclusion of shortcuts by a finite list, all on paper.
[ClockMint](MatrixMortality/ClockMint.lean) verifies both
[variable-base trades and the countdown](audits/clock-mint.md)
on the three affine letters. The component classification,
two-letter NP bound and machine simulation are paper proofs.
[ClockTariff](MatrixMortality/ClockTariff.lean)
deduces the two forced exponent ratios from the polynomial identities
in the [independent-delay tables](audits/clock-ratios.md).
[ClockLatch.incidence](MatrixMortality/ClockLatch.lean) checks the
actual two-matrix products and both directions of the
[exponent reading](audits/clock-latch.md) for every finite list of
steps. [ClockLatch.misses](MatrixMortality/ClockLatch.lean) proves
that no word of this pair takes [3:5] to [1:3]. The
[simultaneous approximation](audits/clock-closure.md),
semilinearity argument, reduction to the polynomial identities
and computation reductions are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[ClockLoss](MatrixMortality/ClockLoss.lean) checks preservation
of the coefficient maximum and the change of relative constant
term in the [finite-place test](audits/clock-reduction.md).
[ClockGlint](MatrixMortality/ClockGlint.lean) proves the full
[no-drop argument](audits/clock-glint.md) on the surviving rows
over the residue field, with arbitrary first occupied position
and coprime rational stretch. It checks the two shear formulas.
Passage to the residue field, assembly of the program theorem and
valuation bounds are paper proofs.
[ClockChorus](MatrixMortality/ClockChorus.lean) checks the change
of chart, large-entry estimate and weighted polynomial return for
[coincident axes](audits/clock-echo.md). The reduction of a program
to a short return and the determinant bound are paper arguments.
[SixDelays](MatrixMortality/SixDelays.lean) checks all three
valuation contradictions for the [four-row timing](audits/six-delays.md);
the derivation of the systems by coefficient comparison is on paper.
[ClockTame.reverse](MatrixMortality/ClockTame.lean) proves the
opposite collision from the commutator order.
[ClockToll](MatrixMortality/ClockToll.lean) checks the pole cost,
the two-sided local product bound and the finite residue exclusions
for [reciprocal transfers](audits/clock-gaps.md). The cycle argument,
product formula and address rigidity are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[ClockTrade.Passage.force](MatrixMortality/ClockTrade.lean) recovers
all nine independent delays and the input from a single output
mark in the [regular binary reduction](audits/clock-trades.md).
The bounds, realizations of both schedules in the scalar equations
and the exact reading on countdown rows are also checked. The word
multiplications, graph simulation and reduction are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [two-position switch](audits/clock-switch.md),
[ClockSwitch](MatrixMortality/ClockSwitch.lean) verifies the raw
products for reading, either order of a switch, the scale change
between switches and the register increment. The unrestricted
prefix and exclusion arguments use an ordinary proof and the
[exact finite cover](tools/certify_clock_switch.py).
Astra 6.3, elicited by @eternalism_4eva.

For [a global budget for reciprocal gaps](audits/fuse-budget.md),
[FuseBudget](MatrixMortality/FuseBudget.lean) checks the potential
bounds, normalized gap, tile and pulse inequalities, the two
exponents, multiplication and the peak bound at any cut. The
matrix and gcd calculations, assembly of the charges, search
and count-mask consequences are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [count mask](audits/count-mask.md),
[Fuse.language](MatrixMortality/FuseLanguage.lean) checks both
directions on arbitrary binary words, including the early exit.
[Fuse.compile](MatrixMortality/FuseMask.lean) covers every finite
support at all durations. [Fuse.compare and Fuse.force](MatrixMortality/FuseWord.lean)
check exact bias readout and singleton word forcing. The extension
to ultimately periodic masks is an ordinary proof.
Astra 6.3, elicited by @eternalism_4eva.

The [fixed-numerator reduction](audits/continued-fraction-digits.md)
uses [Digit.alarm](MatrixMortality/DigitAlarm.lean) and
[Digit.Atlas.parse](MatrixMortality/DigitParse.lean) to extract
a prefix of the prescribed length from an arbitrary digit word
under local residue conditions. [Digit.Window](MatrixMortality/DigitTrade.lean)
checks both trades and the pulse output under the length and
real interval tests. The graph simulation, specialization of the
parameters and assembly into an undecidability proof are ordinary
arguments. Astra 6.3, elicited by @eternalism_4eva.

The [rational affine algorithm](audits/rational-height.md) uses
[HeightLoop.short](MatrixMortality/HeightLoop.lean) to bound the
length of simple cycles with two allowed increments.
[HeightLift.carry](MatrixMortality/HeightLift.lean) moves copies
of a cycle between two visits in either order, preserving the map
and shortening the word. Gathering detours, the visit bound and
the decision procedure are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[PoleJet.growth](MatrixMortality/PoleJet.lean) checks the finite
difference estimate on power series in the
[symbolic affine theorem](audits/symbolic-affine.md).
[SlopeProbe.separation](MatrixMortality/SlopeProbe.lean) bounds
the difference between two logarithmic slopes along a common word
in either time direction. The coefficient and sampling arguments
and decision procedure are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

The [prime dichotomy](audits/prime-dichotomy.md) uses
[PrimeDescent](MatrixMortality/PrimeDescent.lean) for termination
and the mixed spelling and [PrimeAxes](MatrixMortality/PrimeAxes.lean)
for trace and domain inequalities. [PrimeWidth](MatrixMortality/PrimeWidth.lean)
counts words under a delayed separation hypothesis, verified on
the normalized projective line in [PrimeEscape](MatrixMortality/PrimeEscape.lean).
[PrimeReturn](MatrixMortality/PrimeReturn.lean) excludes compact
products of the normalized blocks. [PrimeCylinder](MatrixMortality/PrimeCylinder.lean)
proves dense avoidance and independence of a returning projection
in a compact minimal system. The local normal forms, free group
argument, semilinearity consequence, finite test and identification
of the group closures are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [directed product membership](audits/directed-products.md),
[PrimeReturn](MatrixMortality/PrimeReturn.lean) proves exact trace
growth in a dominant chart, dominance for the three chart changes
and a uniform bridge bound. [PowerGaps](MatrixMortality/PowerGaps.lean)
proves the close-exponent and small-translation alternatives.
For [binary marked walks](audits/binary-walks.md),
[MarkRows](MatrixMortality/MarkRows.lean) reduces cancellation of
ordered lists to a first-site equation and matching displacements.
The Presburger algorithms, sign ordering, application to arbitrary
finite sets of primes and control obstruction are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the extra turn](audits/turn-gap.md),
[TurnGap](MatrixMortality/TurnGap.lean) compares log derivative
sums on forced circuits and gives the parabolic escape estimate.
[EndLabels.both_ends](MatrixMortality/EndLabels.lean) preserves
joint approximation with a compact group label under arbitrary
prescribed end factors for a compact minimal action by continuous
surjections. [StripCarry.local_iff](MatrixMortality/StripCarry.lean)
characterizes numerical cancellation in a rational radix greater
than one by bounded integer carries placed near nonzero digits.
The reduction to these lemmas, the real classification and the
semilinear count algorithm are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the three-tick comparison](audits/three-tick.md),
[ParabolicDial.returns](MatrixMortality/ParabolicDial.lean)
characterizes every return to one on the unrestricted pair,
for all integer parameters at least two.
[DialLatch.transfer](MatrixMortality/DialLatch.lean) checks
the one-shot equivalence at parameter two by column incidence.
The sharp lag and the parsing of all successful words in the
three blocks are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the four neighbors](audits/four-neighbors.md),
[DialShadow](MatrixMortality/DialShadow.lean) checks the local
bound on the squared height of a seed, the obstruction to covering
a denominator with four small overlaps, and the choice of short
exponents for all directions at least seven. The denominator
estimates, cycle contradiction and bound on the connectors are
ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [products of the two rates](audits/monomial-pulse.md),
[DialResidue.grid](MatrixMortality/DialResidue.lean) checks
the grid obstruction for two arbitrary finite addresses over
every parameter p ≥ 2. The trimming and classification of
binary pulses are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [binary transit](audits/binary-transit.md),
[BinaryWindow](MatrixMortality/BinaryWindow.lean) proves that every
nonzero doubling orbit at odd denominator meets one of three windows.
[BinaryTransit](MatrixMortality/BinaryTransit.lean) turns a modular
condition into a positive word on integral columns.
[BinaryConnect](MatrixMortality/BinaryConnect.lean) proves that
x+1 and 2x/(1−4x) connect every pair of rational points of odd
denominator. The path-size bound and all-coefficient classifications
are ordinary proofs. The [ternary case](audits/ternary-transit.md)
uses an [exact finite calculation](tools/certify_ternary_transit.py).
Astra 6.3, elicited by @eternalism_4eva.

For [sparse generation](audits/power-slices.md),
[PowerWindow](MatrixMortality/PowerWindow.lean) proves lifting at a
finite packet of primes. [SquareBridge](MatrixMortality/SquareBridge.lean)
uses the explicit hypothesis `SquareSieve`: three fixed prime bases
represent all nonzero squares at arbitrarily large primes in the
stated progressions. [SliceSigns](MatrixMortality/SliceSigns.lean)
and [SliceColumns](MatrixMortality/SliceColumns.lean) give the
reciprocity rules and five- and six-shear reductions.
[PowerSlice](MatrixMortality/PowerSlice.lean) proves, under this
single sieve hypothesis, generation of Γ₁(N) by W and the lower
slice N bʲ, and the exact group generated by the upper slice bʲ
for b coprime to N, each on a subprogression inside every progression.
The sieve input, general recurrences and reduced-index refinement
are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [power divisors](audits/slice-saturation.md),
[SliceCross](MatrixMortality/SliceCross.lean) and
[SliceSwap](MatrixMortality/SliceSwap.lean) prove the symmetric
column reduction and the square-divisor exchange under `SquareSieve`.
[SliceAction](MatrixMortality/SliceAction.lean) and
[SliceTail](MatrixMortality/SliceTail.lean) reach all commutators
with Γ(N). With the additional central quotient lemma
`PrincipalCenter N`, [SliceSaturation](MatrixMortality/SliceSaturation.lean)
proves the exact upper slice for all sufficiently divisible q.
Both inputs, effectivity and the description-length bound have
ordinary proofs. Astra 6.3, elicited by @eternalism_4eva.

For [displaced divisors](audits/slice-offset.md),
[SliceSaturation](MatrixMortality/SliceSaturation.lean) gives
the exchange criterion on filters, [SliceShift](MatrixMortality/SliceShift.lean)
splits q−h for every nonzero integer h using first powers of
primes, and [SliceOffset](MatrixMortality/SliceOffset.lean) gives
a finite set of prime tests sufficient away from h itself, under
`PrincipalCenter N` alone. The primes may be taken above any cutoff
or from any set meeting every reduced progression infinitely often.
Effectivity and the corollaries are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the nonnegative part](audits/positive-part.md),
[PositivePart](MatrixMortality/PositivePart.lean) checks the
indecomposable family and factor test, finite digit induction
for unbounded runs, telescoping through the changes of frame,
the rank-one formula and the two count identities. The real
and congruence choices of frames, application of divisor ratios,
length and language arguments are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [integer-slope transit](audits/prime-transit.md),
[TransitColor](MatrixMortality/TransitColor.lean) proves the exact
stationary test for the split n = ab with a > 1 and coefficient n,
assuming `SquareSieve`. [TransitSigns](MatrixMortality/TransitSigns.lean)
and [TransitSieve](MatrixMortality/TransitSieve.lean) match the
four crossings. [TransitRun](MatrixMortality/TransitRun.lean),
[TransitSupply](MatrixMortality/TransitSupply.lean) and
[TransitMatch](MatrixMortality/TransitMatch.lean) realize them by
forward words. [TransitSwitch](MatrixMortality/TransitSwitch.lean)
changes the Jacobi sign. [TransitStation](MatrixMortality/TransitStation.lean)
removes the auxiliary restrictions at the two ends.
[TransitHalf](MatrixMortality/TransitHalf.lean) proves the exponential
translation-block lower bound for half-steps unconditionally and
reachability using the sieve hypothesis. Reflection at a = 1, all
other profiles, the 26-run bound and the finite metric are ordinary
proofs. Astra 6.3, elicited by @eternalism_4eva.

For [two-word transfer](audits/cusp-transfer.md),
[CuspShadow](MatrixMortality/CuspShadow.lean) proves the arithmetic
of determinant-preserving approximation and
[CuspReturn](MatrixMortality/CuspReturn.lean) proves the exact
return criterion in dimension two. [CuspSpin](MatrixMortality/CuspSpin.lean)
deduces approximation of every unimodular matrix of determinant one.
For x+1 and −1/(1+nx), [CuspRun](MatrixMortality/CuspRun.lean)
and [CuspStock](MatrixMortality/CuspStock.lean) check the fixed-row
word and the supply of arbitrary representatives.
[CuspBridge](MatrixMortality/CuspBridge.lean) and
[CuspStation](MatrixMortality/CuspStation.lean) prove communication
within a signed residue of any stationary profile under
`SquareSieve`. Under that hypothesis and the return condition
[CuspMixed](MatrixMortality/CuspMixed.lean) proves transitivity
for any alphabet spelling these two maps. The higher-dimensional
return criterion, the alternate pair, prime classification, graph
algorithm and fixed-matrix complexity are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [one-cycle transfer](audits/one-cycle.md),
[TransitWeights](MatrixMortality/TransitWeights.lean) and
[TransitSieve](MatrixMortality/TransitSieve.lean) allow rational
square weights under `SquareSieve`. [VolleyChain](MatrixMortality/VolleyChain.lean)
and [VolleyBridge](MatrixMortality/VolleyBridge.lean) turn a
[spelled matrix family](MatrixMortality/VolleyRow.lean) into
paths under that hypothesis. For −1/(x+a/b) with positive a,
b ≥ 2 and a(a+bt) = b²+1 for t ≥ 0, [VolleyPell](MatrixMortality/VolleyPell.lean)
constructs the family. [VolleyOrbit](MatrixMortality/VolleyOrbit.lean)
proves the exact orbit test for reduced denominators prime to b
modulo the sieve. The general cycle criterion, all other profiles,
the algorithm and complexity are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [two doublings](audits/binary-digits.md),
[DigitLift](MatrixMortality/DigitLift.lean) proves that all
formal dyadic words can be simulated at sufficiently fine scales,
and that a triangular return with equal diagonal entries gives
translations of both signs. [DigitTrace](MatrixMortality/DigitTrace.lean)
checks the normalized commuting calculation and the six-divisor
alternative under its trace hypotheses. The auxiliary return,
local preparation and all-endpoint transfer are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [general crossing](audits/digit-crossing.md),
[DigitLift](MatrixMortality/DigitLift.lean) works for any integer
base above one and any solid open interval.
[DigitFibre](MatrixMortality/DigitFibre.lean) proves the quadratic
bound of two offsets from one occurrence of a letter. The prime
dichotomy application, simultaneous pole, restricted return and
group test are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [rational digit bands](audits/rational-bands.md),
[GapFork](MatrixMortality/GapFork.lean) proves the cyclic cut and
label recurrence under expansion and relative compactness.
[RationalStrip](MatrixMortality/RationalStrip.lean) proves the
finite strip and the minimum in the constant-digit residue.
[DigitLift](MatrixMortality/DigitLift.lean) proves the rational
grid address, simulation and signed shifts. The geometry, threshold
limits, local preparation, formal return and decision are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [moving edge](audits/loosened-collatz.md),
[Ferrers](MatrixMortality/Ferrers.lean) proves the equivalence between
integral paths with prescribed counts and weighted diagrams for two
coprime bases. [FerrersGap](MatrixMortality/FerrersGap.lean) proves
the rectangle bounds and the family of missing values under the
two stated inequalities. Infinitude, the sufficient patch condition,
[short powers](audits/short-powers.md) and the [affine repetition
bound](audits/affine-repetition.md) are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [loosened Collatz](audits/collatz-cover.md),
[FerrersCut](MatrixMortality/FerrersCut.lean) checks both diagram
recursions. [FerrersLift](MatrixMortality/FerrersLift.lean) and
[FerrersCover](MatrixMortality/FerrersCover.lean) deduce the solid
patch from a board satisfying four conditions. With the unconditional
[power ratio theorem](MatrixMortality/PowerRatios.lean),
[Loosened](MatrixMortality/Loosened.lean) proves communication with
arbitrary lower bounds and residues on both move counts under just
that board hypothesis. The [integer checker](tools/certify_loosened_collatz.rs)
constructs and checks the board outside Lean. The simple-cycle
corollary and all-rational decision have ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [two words of slopes two and one third](audits/affine-words.md),
[AffineLadder](MatrixMortality/AffineLadder.lean) checks the Euclidean
subtractions, both word counts and the local and real coordinate
conditions. [AffineSwitch](MatrixMortality/AffineSwitch.lean) proves
the real scale choice and lifting of formal paths under the stated
clearance, connection, reversibility and preparation hypotheses.
[LoopReturn](MatrixMortality/LoopReturn.lean) checks the insertion
of an expanding loop and production of both translation signs from
the normalized connectors. The affine orbit decision, switch and
connector constructions are ordinary proofs using the preceding
communication result.
Astra 6.3, elicited by @eternalism_4eva.

For [negative halving](audits/negative-half.md),
[NegativeHalf](MatrixMortality/NegativeHalf.lean) proves soundness of the
ternary descent checker. [NegativeCertificate](MatrixMortality/NegativeCertificate.lean)
checks the full tree in the kernel and proves the integer orbit and a
logarithmic word bound. [DyadicOrbit](MatrixMortality/DyadicOrbit.lean)
proves the unrestricted orbit from zero, the reciprocal crossing criterion
and the integer mortality test, including zero inputs.
[SixOrbit](MatrixMortality/SixOrbit.lean) proves the extension to all
denominators supported on two and three. The binary group implication
is a paper deduction.
Astra 6.3, elicited by @eternalism_4eva.

For the [two-ended cover](audits/signed-cover.md),
[TwinCuts](MatrixMortality/TwinCuts.lean) restores the two strips
as a word, including the integral reverse walk.
[SignedCover](MatrixMortality/SignedCover.lean) proves the solid
cone assuming the bottom and tile checks.
[SignedLanding](MatrixMortality/SignedLanding.lean) proves rational
landing on compatible progressions and integer communication under
that same hypothesis. The [checker](tools/certify_signed_cover.rs)
verifies both obligations outside Lean. The rational algorithm,
binary transfer and [incidence window theorem](audits/affine-window.md)
are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [near the dyadic hold](audits/dyadic-annulus.md),
[DyadicAnnulus](MatrixMortality/DyadicAnnulus.lean) proves the
path determinant, transport from the centre with bounds on both
coordinates and the two exact final corrections. The box counts,
choice of path and uniform annulus theorem are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [one prime and two alternating shifts](audits/prime-ladders.md),
[PrimeLadders](MatrixMortality/PrimeLadders.lean) proves the
alternating phase lift, exact seed-column scaling, availability
of two adjacent pivots and the local splice, the row identities
and the change of scale. The prime choices, rigidity, coverage,
endpoint and group theorems are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [divisor ratios with restricted primes](audits/restricted-primes.md),
[RestrictedPrimes](MatrixMortality/RestrictedPrimes.lean) checks
neutral products on disjoint supports, the residue pivot,
cancellation and the resulting four shears, the half turn
and the finite labels from two. The density theorem,
local approximation, descent and decision are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [cycles along every polynomial](audits/polynomial-cycles.md),
[PolynomialCycles.closingSign, Gap.ofSplit and returnWords](MatrixMortality/PolynomialCycles.lean)
prove the last-character identity, split divisibility test and
raw column construction including the turn count of the loop.
The local rows, density proof and group and endpoint tests are
on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [three ways through a rotating gap](audits/rotating-gaps.md),
[RotatingGaps.Row.close, Row.periodic, folded and skipped](MatrixMortality/RotatingGaps.lean)
prove the signed return construction, its specialization from
a finite residue check, and the unbounded rows on two exceptional
progressions. The other rows use an [integer checker](tools/certify_rotating_gaps.py).
The stable-column bridge and all-endpoint criterion are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [polynomial targets in dense orbits](audits/polynomial-targets.md),
[PolynomialTargets.determinantSign, squareTransfer and landing](MatrixMortality/PolynomialTargets.lean)
prove the reciprocity identity, its stability under a square twist
and construction of the primitive hit from the root, congruences
and size bounds. The polynomial decision and density theorems use
ordinary proofs, including Hilbert irreducibility and Chebotarev.
Astra 6.3, elicited by @eternalism_4eva.

For [both ends ready](audits/ready-cuts.md),
[ReadyCuts.splice, Cover.ink, Cover.solid, Cover.align and Cover.integers](MatrixMortality/ReadyCuts.lean)
prove the two residue lifts, reconstruction, induction, count
selection and integer communication given a cover. The specific
board uses [integer checks](tools/certify_ready_cuts.rs) and
an ordinary proof. Rational decision and binary transfer are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [no six-way split](audits/rotation-cover.md),
[RotationCover.fill, uncouple, six and weights](MatrixMortality/RotationCover.lean)
prove the abstract product filling step, cancellation of finite
prefix dependence, parity of the order-six trace recurrence and
the numerical bounds for small primes. Realizing the hypotheses
by projectivities, the split classification and the exceptional
endpoint estimate use ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [dense misses](audits/dense-misses.md),
[DenseMisses.matchSymbol and twelve](MatrixMortality/DenseMisses.lean)
prove the Jacobi obstruction for unrestricted words of the two
integral matrices and the miss from 12 to 68/5. Real and residue
approximation, the counts and the digit automaton bounds use
ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [automatic traps](audits/automatic-traps.md),
[TrapRigidity.collision, wait, carry and address](MatrixMortality/TrapRigidity.lean)
give the period of a finite harmonic table, the prime-power lift
for a composite multiplier and both finite-kernel transfers given
their arithmetic hypotheses. The density argument, construction of
the hypotheses and classification use ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [an echo one block later](audits/echo-switch.md),
[EchoSwitch.cover, table and margins](MatrixMortality/EchoSwitch.lean)
give the carry calculation with incoming switches and the integer
inequalities for the rates and small cases. The [dyadic
codes](tools/certify_echo_switch.rs) and [ternary
vectors](tools/certify_low_visit.rs) are reproducible finite
computations outside Lean. The construction and decision as a
whole use ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [writing on the way back](audits/return-trip.md),
[MovingStrips.table](MatrixMortality/MovingStrips.lean)
checks the positive weights and the strict entropy and gain
inequalities for the listed periods at orders 3 through 24.
The strip construction, phase schedule, application of the
projection theorem and resulting decision are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [a handful of slopes](audits/sparse-slopes.md),
[SlopeBurst.average](MatrixMortality/SlopeBurst.lean) bounds
the sum of projected cell sizes by the diagonal cells.
[ProfileDip.budget](MatrixMortality/ProfileDip.lean) controls
the total number of dips at every power of the scale in terms
of the squared unit increments. The selection of distances,
information estimates and conclusion are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [one bit per letter](audits/letter-budget.md),
[StripPaths](MatrixMortality/StripPaths.lean) gives the word,
the count at eight heights and injectivity for arbitrary odd
parts. [Overlay](MatrixMortality/Overlay.lean) turns two
collision bounds into a dense image. [PhaseRepair](MatrixMortality/PhaseRepair.lean)
selects a common list of switches for many phases. The
multiplier estimates, pass schedule, odd digits, asymptotics
and decision are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the two directions of a bit](audits/crossed-bits.md),
[CrossedBits](MatrixMortality/CrossedBits.lean) spells the
two kinds of switches together with their exact counts and
offsets. [SwitchCarry](MatrixMortality/SwitchCarry.lean)
proves the carry expansion for either sign of 2/3 at every
delay h ≥ 2. The string classification, quadratic separation
and entropy argument for point hits are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the price of a missing inverse](audits/missing-inverse.md),
[ReturnMirror](MatrixMortality/ReturnMirror.lean) checks the
binary reversal and multiplier-one trip.
[OrbitCharge](MatrixMortality/OrbitCharge.lean) checks the
return potential, joining signed end pieces, transfer over
a finite family of frames and the periodic count.
[FareyTurn](MatrixMortality/FareyTurn.lean) verifies the
nonnegative change between Farey cells, its bounded column
and the grid count over variable orders. The gap theorem is
an ordinary proof. The nondiscrete reduction to arithmeticity
uses Wang IV, not a Lean assumption.
Astra 6.3, elicited by @eternalism_4eva.

For [two failures give away the slope](audits/two-failures.md),
[MissingResidue](MatrixMortality/MissingResidue.lean) bounds
the information in two observations of a distribution with
a hole, before and after a correlated translation.
[SingleDrop](MatrixMortality/SingleDrop.lean) proves the count
with one exceptional symbol, the difference code for the
multiplier and the entropy budget. The block assembly,
power saving, dimension bound and decision are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the unread bits](audits/unread-bits.md),
[BackwardBit](MatrixMortality/BackwardBit.lean) spells the
simultaneous swaps across adjacent zeros with the exact
counts and affine action. [BitSpacing](MatrixMortality/BitSpacing.lean)
selects a clear multiple given an approximation bound and
iterates a fractional drop on clear scales.
[MissingResidue](MatrixMortality/MissingResidue.lean) proves
the one-block entropy gain under independent random translation.
[ShiftingDigits](MatrixMortality/ShiftingDigits.lean) bounds the
growth from one digit set of bounded additive order in a finite
abelian group. The [cycle test](tools/certify_unread.rs) is a
finite computation. The reader argument, arithmetic estimates
and decision are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [packing rows of affine words](audits/packed-rows.md),
[DiagonalWord](MatrixMortality/DiagonalWord.lean) realizes every
admissible diagonal profile with the stated counts and affine
action. [BitPaths](MatrixMortality/BitPaths.lean) bounds the
exponential moment of the cheapest path over independent fair
bits. [RowPacking](MatrixMortality/RowPacking.lean) proves that
packing translates for a fixed number of equal labels implies
existence of common right multiples for each such pair in a
left cancellative monoid. The construction of positive density,
the two applications to affine words and the decision for
common points are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [a single visit to the lowest level](audits/low-visit.md),
[SparseFrequencies](MatrixMortality/SparseFrequencies.lean)
checks that the integer errors identify the initial frequency,
bounds the total mass for permuted blocks from per-symbol costs,
and derives full support for subset sums modulo any positive
integer from mass below two. The [finite residue checks](tools/certify_low_visit.rs)
are exact computations. The cost estimate, words and decision
are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [a spare letter in every bit string](audits/bit-pulse.md),
[BitPulse](MatrixMortality/BitPulse.lean) proves the normalized
reader's link to actual words, the exact change after a delayed
pulse and the uniform local-field separation behind the cutoff.
The greedy reading, scheduling, odd residues and decision procedure
are ordinary proofs. The small powers of three use an
[integer check](tools/certify_bit_pulse.py).
Astra 6.3, elicited by @eternalism_4eva.

For [one band between integer powers](audits/prime-sweep.md),
[PrimeSweep](MatrixMortality/PrimeSweep.lean) checks the product
induction from equal-rate density and the limiting actions, and
the real placement of the offset under a signed-side condition.
[PowerRatios](MatrixMortality/PowerRatios.lean) now handles
independent real bases. The local inputs, arithmetic and decision
procedure are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [staggered swaps](audits/staggered-swaps.md),
[RationalReset](MatrixMortality/RationalReset.lean) checks the
progression given pairwise mergers and the uniqueness of an
admissible root in a finite minimum set.
[StaggeredSwaps](MatrixMortality/StaggeredSwaps.lean) checks
the staircase and transverse indices, independent delays and
protection of earlier digits. For the
[sixfold rotation](audits/sixfold-returns.md),
[SixTurn](MatrixMortality/SixTurn.lean) checks the turn formula,
a family of periodic marks and the certificates at ±4/5.
The Fourier argument, assembly of a band, counting obstruction
and group consequences are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [reflected gaps](audits/reflected-gaps.md),
[ReflectedGap](MatrixMortality/ReflectedGap.lean) checks
transport of quadratic forms between symmetric pivots, the
discount on an odd run and the inequality for shortening
strict squares. For the [spectral algorithm](audits/ordered-products.md),
[SquareTrace](MatrixMortality/SquareTrace.lean) gives exact
trace equality on a repeated block with small area, for either
direction of the support inequalities. The reductions, spectral
algorithm and local price estimates are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [two peaks on a tree](audits/two-peaks.md),
[TwoPeaks](MatrixMortality/TwoPeaks.lean) verifies the bound
on one of two commuting translations when the lifted detours
avoid both cut balls. It also checks cone invariance and the
extra gain from changing turns in the real order-two and
order-three model. The height obstruction, gap criterion
and polynomial algorithms are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [a finite group and one more matrix](audits/end-cover.md),
[EndCover](MatrixMortality/EndCover.lean) verifies that a level
dividing both end determinants divides the lcm of the two
inward contents when the whole product is primitive there.
It also checks separation of powers, the content ceiling
and the coprime split forced by a pair of small contents.
The search and the density claims are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [a finite set of gaps](audits/finite-gaps.md),
[WanderingGap](MatrixMortality/WanderingGap.lean) verifies that
two distinct points remaining within branch distance have
unbounded total separation, given the local distance law with
Lipschitz log weights and dense unbounded accumulated gain.
The real classification, strict growth criterion and application
to the point problem are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [one cut for all discrete places](audits/shared-cut.md),
[SharedCut](MatrixMortality/SharedCut.lean) verifies the sum-norm
product inequality, the height estimate at a cut and the crossing
of a tree cut by any chain of bounded jumps. Discreteness tests,
the real chain, sign propagation, synchronization and the group
orbit algorithms are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [one prime and one stack](audits/one-stack.md),
[HalfTurn](MatrixMortality/HalfTurn.lean) verifies the determinant
sign, descent to infinity and preservation of zero on returns there.
[OrbitStack](MatrixMortality/OrbitStack.lean) verifies the stack
update and that overflows do not lose any word whose additive cuts
fit. The distance laws for projective matrices, finite tables,
determinant costs, decision and density results are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the cost of one miss](audits/local-defect.md),
[TwoEnds](MatrixMortality/TwoEnds.lean) checks splicing opposite
resets around a free word, propagation through a finite permutation
extension even from an orbit limit, and the two counting inequalities.
The prime geometry, realization at a specified input, height bounds
and local-to-global theorem are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [almost all local hits](audits/local-hits.md),
[LocalHits](MatrixMortality/LocalHits.lean) checks simultaneous
selection across exceptional gaps, the common triangular frame,
the finite-index cut argument, the dot-product bound and the
bounded walk producing a nonempty cancellation. The density
arguments, choice and assembly of the loops, group conclusion
and global decision are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [finite frames](audits/cusp-cut.md),
[CuspCut](MatrixMortality/CuspCut.lean) proves that a nonunit
gives a whole right ideal avoiding all changes of colour across
a finite cut. It checks the row inequality at a sign change
and the compact choice of frames for closed nested sets omitting
each direction with infinite inverse orbits. The matrix limits,
stabilizers and rational application are on paper. Only the
nondiscrete application uses Wang IV.
Astra 6.3, elicited by @eternalism_4eva.

For [one reversible orbit](audits/reversible-orbit.md),
[CuspLoop](MatrixMortality/CuspLoop.lean) proves generation by
positive loops from two-sided coset visits, inversion from
inverse loops, the lower shear for a repeatable affine word,
the diagonal change on every lap and closure of the slope
monoid under inverses from a spanning product. The geometric
and arithmetic applications, the sign argument and
[window transfer](audits/ordinary-windows.md) are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [six runs](audits/six-runs.md),
[ShearCut](MatrixMortality/ShearCut.lean) proves literal word
collisions at 14/19, 15/19, 16/19 and 10/11. It checks the prefix
formula, both cut identities and the bound excluding a second
digit of 600 or more from the cut conditions at 10/11. The
reduction to these conditions is on paper and
[the finite check](tools/certify_shear_wall.py) is external.
The [parabolic flats theorem](audits/parabolic-flats.md) is on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [opposite shears](audits/opposite-shears.md),
[ShearPath](MatrixMortality/ShearPath.lean) proves the direct
return from two divisor tests, the negative translation and both
inverse words, and the finite cover implication through a reached
eigenline with eigenvalue (−1/q)ᵏ for positive k. It also proves
the repeated-block identity and both forward inverses for numerator
four at every odd denominator greater than one. The transfer from
a cycle, the group identification, the
[denominator count](audits/shear-sieve.md),
[freezing theorem](audits/frozen-powers.md) and winding
obstructions are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [same-sign shears](audits/same-sign.md),
[ShearLane](MatrixMortality/ShearLane.lean) verifies the simultaneous
residues at the last step, the induction from divisor supplies
and the exact matrix action with the product of the chosen scales.
The sign table, selection of compatible heights, run bounds and
exceptional count are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [the reciprocal five halves](audits/five-halves.md),
[FiveHalves](MatrixMortality/FiveHalves.lean) proves the price
rules including mixing and rounding, strict descent near one on
both sides, and the entire trip to one from the cover hypothesis.
The [congruence cover](tools/certify_five_halves.rs) supplies that
hypothesis outside Lean. The reverse trip uses the
[interval cover](tools/certify_parity_intervals.py) and paper
induction of the next entry.
Astra 6.3, elicited by @eternalism_4eva.

For [positive shears at all heights](audits/parity-shears.md),
[ParityShears](MatrixMortality/ParityShears.lean) proves the
equivalence between shear reachability and reciprocal reachability
with matching parity, and the exit-stage reduction near minus one.
The [interval](tools/certify_parity_intervals.py) and
[residue](tools/certify_parity_shears.rs) covers are checked outside
Lean. The height inductions and sign table are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [two positive shears at prime depth](audits/prime-depth.md),
[PrimeDepth.uniform](MatrixMortality/PrimeDepth.lean) obtains a
uniform depth from local descent on compact spaces in two directions
and reversibility in the union. The same file checks both three-shift
calculations, the last integer subtraction, and the normalized loop
and inverse. Quadrant transport, digit recurrence, construction of
the covers and the final application are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [squarefree shear grids](audits/squarefree-shears.md),
[SquarefreeShears](MatrixMortality/SquarefreeShears.lean) checks
the unit progression, two-shift normalization, matched-digit
arithmetic, determination of an unordered pair in the fourth
moment, the forbidden landing congruence and its factorization.
The counting, descents and application of uniformity are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [positive shears at almost every denominator](audits/divisor-ratios.md),
[DivisorRatios](MatrixMortality/DivisorRatios.lean) checks the
ternary collision sum, second-moment inequality, matrix factorization
and sign test, lattice complement bounds, loop identities at both
places, subtraction at a forbidden direction and the final
inverse estimate. The prime estimates, probability argument,
matrix choices and assembly of the descents are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [cheap paths](audits/cheap-paths.md),
[PacketSteering](MatrixMortality/PacketSteering.lean) checks
the paired gap, fixed-point displacements, the local three-entry
solution and negative sign test.
[PacketProjection](MatrixMortality/PacketProjection.lean) checks
the local divisions, simultaneous choice of exponent and gain
at a change. [PacketBudget](MatrixMortality/PacketBudget.lean)
checks the two return identities and abstract duration bound.
The spelling, descents, finite certificates, density and algorithm
are on paper. Astra 6.3, elicited by @eternalism_4eva.

For [deep powers in a parabolic pencil](audits/deep-pencils.md),
[PrimeBridge](MatrixMortality/PrimeBridge.lean) proves the coupled
congruences given the anchor, sign conditions and square sieve.
[PrimeTransport](MatrixMortality/PrimeTransport.lean) checks the
four shifts, transverse and suffix formulas and digit identities.
[DeepStates](MatrixMortality/DeepStates.lean) checks the content,
complement, signed updates and lift arithmetic. The prime choices,
descent, finite graph argument and algorithm are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [mixed slopes](audits/mixed-slopes.md),
[PositiveBasis](MatrixMortality/PositiveBasis.lean) checks the change
of generators, including the count columns and the reversed second
letter. [PowerRatios](MatrixMortality/PowerRatios.lean) and
[DigitWindow](MatrixMortality/DigitWindow.lean) prove density on
progressions and exact landing. [DigitReset](MatrixMortality/DigitReset.lean)
fills an interval from bounded representatives and all differences.
[DigitShot](MatrixMortality/DigitShot.lean) checks the signed binary
case of that interval and constructs words in the original pair under
the normalized action, interval, alignment and sign hypotheses. The
general difference property, arithmetic preparations and decision
procedure are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [turning digits](audits/turning-digits.md),
[PowerWindow](MatrixMortality/PowerWindow.lean) includes simultaneous
lifting at two. [TurningDigits](MatrixMortality/TurningDigits.lean)
checks the fixed precision for all denominator depths, landing by
a block of arbitrarily large exponent divisible by the specified
period, and backward steering with a prescribed base-prime ball.
The band, orbit preparations, change of denominator primes and
decision theorem are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [positive affine slopes](audits/reverse-peaks.md),
[ReversePeaks](MatrixMortality/ReversePeaks.lean) verifies forward
preservation of the guard, the backwards score loss in terms of
distinct marks, and the height and depth cutoffs under a score
ceiling. The application to rational points, coverage of real
scales, exceptional count and rotation argument are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [cheap inverse blocks](audits/cheap-blocks.md),
[CheapBlocks](MatrixMortality/CheapBlocks.lean) proves the linear
height ceiling from blocks with controlled loss and the full
path bound from the ceiling at first depth zero. The local cover
test, affine application and binary address calculations are on
paper. Astra 6.3, elicited by @eternalism_4eva.

For [the two denominator boundaries](audits/cross-charge.md),
[CrossCharge](MatrixMortality/CrossCharge.lean) derives the
two-score path bound from the guard, linear ceiling and step
laws. It checks the price comparison from bounds on the log
ratio and the complete residue cover at 9/16. The application,
sharpness example and larger covers are outside Lean.
Astra 6.3, elicited by @eternalism_4eva.

For [moving the translations](audits/clipped-address.md),
[ClippedAddress](MatrixMortality/ClippedAddress.lean) checks
the edited counts, the numerator and denominator inequalities
and the path bound from the edited-term witness. The affine
application is on paper, with exact finite covers outside Lean.
Astra 6.3, elicited by @eternalism_4eva.

For [odd denominators](audits/twin-addresses.md),
[TwinAddresses](MatrixMortality/TwinAddresses.lean) realizes both
addresses by one word with the prescribed counts, including a
reserve, and proves insertion at a stationary carry over a ring
where two has finite multiplicative order. Delayed row alignment
and range reductions are on paper. The
[finite checks](tools/certify_twin_addresses.rs) run externally.
Astra 6.3, elicited by @eternalism_4eva.

For [last crossings](audits/dyadic-toll.md),
[DyadicToll](MatrixMortality/DyadicToll.lean) verifies the price
of the last translated step, credit transfer and the resulting
bound on a chain. The residue construction, real ceiling, cut
selection and termination argument are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For the [trit problem](audits/forced-trit.md),
[ForcedTrit](MatrixMortality/ForcedTrit.lean) proves the three
branch bounds and recovers the height list from the drop and
last-height conditions, real offset bound and residue. The
bounded cover is checked separately in Python. The two oracle
reductions and rational address argument are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For the [exceptional targets](audits/trit-sieve.md),
[TritSieve](MatrixMortality/TritSieve.lean) verifies determinant
separation, propagation and stopping of the rational budget,
the tree bound and the weights at q ≥ 22. The exact checks for
q = 10, 14 are separate. The word decomposition, all-denominator
bound and decision with short certificates are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For the [opposite reading](audits/counterread.md),
[Counterread](MatrixMortality/Counterread.lean) checks the
contraction of a bounded reading and the exclusivity of
translated choices at five and seven, including the exclusion
of extra slots at a join. Table generation is a separate
calculation. The oracle equivalences are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [exact letter counts](audits/count-fan.md),
[CountFan](MatrixMortality/CountFan.lean) checks the strip
obstruction for semilinear sets, the error after subtracting
a near-edge pair and a coset representative, and the signs
in the return basis. The seventeen-trit check is separate.
The multiplicity and lattice arguments are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [the language of hits](audits/marked-pump.md),
[MarkedPump](MatrixMortality/MarkedPump.lean) proves the
finite-trace criterion for regularity, its necessary direction
for sublanguages and the three-point inference from four pump
counts. The grammar argument, projective cases and affine
dichotomy are on paper. Astra 6.3, elicited by @eternalism_4eva.

For [common multiples](audits/affine-fork.md),
[AffineFork](MatrixMortality/AffineFork.lean) checks that
displacement controls give common multiples, the signed
digit interval and the denominator transfer. It also checks
simultaneous denominators under an open-set criterion and the
return construction from a prefix with no dead ends. Local
preparation and the decision algorithms are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [the fork at ten](audits/twin-seal.md),
[TwinSeal](MatrixMortality/TwinSeal.lean) proves the last
crossing, the finite reverse sweeps, the exact two endings and
the entire language from clean high sources to the fixed point
at every positive delay. It also proves both forced blocks
with inverse slope of valuation −1 at two. The address and
regularity arguments for varying blocks are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [borrowing missing digits](audits/digit-debt.md),
[DigitDebt](MatrixMortality/DigitDebt.lean) checks the affine action
and counts of a path with possibly negative intermediate heights.
[DigitClash](MatrixMortality/DigitClash.lean) checks that a pair of
readings fixes the slope parameter modulo the claimed prime power
under the height and nonexceptional-increment hypotheses. The
density bound and certificate algorithm are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [bands of addresses](audits/digit-band.md),
[DigitPack](MatrixMortality/DigitPack.lean) packs finitely many
offsets from arbitrary initial vertices given paired differences
and residue readings. [DigitBand](MatrixMortality/DigitBand.lean)
proves the signed-base path identity, carry bound and band from
the difference and coverage conditions. The matrix Fourier proof
of differences and the affine applications are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [ternary reserve](audits/ternary-debt.md),
[TernaryDebt](MatrixMortality/TernaryDebt.lean) realizes every
balanced difference and pays off a path after packing restricted
carries. [TernaryTable](MatrixMortality/TernaryTable.lean) proves
that a periodic reserve table yields a band of forward words,
including their exact action and counts. The sign compression
and endpoint transfer are paper proofs; the [table check](tools/certify_ternary_debt.py)
is an external finite calculation.
Astra 6.3, elicited by @eternalism_4eva.

For [ternary landing](audits/ternary-landing.md),
[TernaryClose](MatrixMortality/TernaryClose.lean) packs finite
sets of carries even when a read leaves a power of n downstairs.
[TernaryLanding](MatrixMortality/TernaryLanding.lean) proves the
interval of exact forward words from a block losing d levels
per k digits with |n|ᵈ < 3ᵏ. The reduction to the finite recurrence,
the sharpness argument and orbit decisions are ordinary proofs.
The [finite check](tools/certify_ternary_landing.rs) covers signed
bases through 32, prime to three.
Astra 6.3, elicited by @eternalism_4eva.

For [a second ternary window](audits/ternary-relay.md),
[TernaryRelay](MatrixMortality/TernaryRelay.lean) proves that a
cover closed under the three standard trits pays for actual
continuations of arbitrary length. It also classifies the possible
ends in the forced-first-step example. The [Rust checker](tools/certify_ternary_relay.rs)
constructs the covers separately. The second-order congruence,
price lookup and transfer to the landing theorem are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [the dilation test](audits/bridge-cost.md),
[BridgeCost](MatrixMortality/BridgeCost.lean) proves the
shift invariance, diagonal and reciprocal bounds on weighted
content, and the two real growth inequalities. For
[tripling](audits/tripling.md),
[Tripling.transitive](MatrixMortality/Tripling.lean) proves
positive transitivity from the forward price and backward
interval statements, including the neutral cycle and the
unbounded pole run. The [finite checks](tools/certify_tripling.py)
are separate. For [parabolic gaps](audits/parabolic-peaks.md),
[GapStretch.product](MatrixMortality/GapStretch.lean) multiplies
the real quadratic gains for arbitrary lists of companion matrices
of the same positive determinant with real roots. For
[reversing gaps](audits/reversing-gaps.md),
[ReversingGap](MatrixMortality/ReversingGap.lean) proves the
real trace squeeze, the quadratic identity and its product
bound for arbitrary symmetric factors with the stated signs,
and the two trace inductions for the prime-power case. The
local norm estimate, the [closed multicone criterion](audits/closed-cones.md), the sharp
thresholds and the decision algorithms are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [two positive shears at prime denominators](audits/prime-shears.md),
[ShearLens](MatrixMortality/ShearLens.lean) proves the two iteration
bounds at an integral center. It removes excess congruence depth
while retaining a unit bottom and bounded coordinates, and magnifies
the transverse coordinate in reverse up to a prescribed threshold
with bounded displacement. The realization by words, steering sieve,
rigidity arguments and density-one decision test are paper proofs.

For [dyadic escape](audits/dyadic-escape.md),
[DyadicEscape](MatrixMortality/DyadicEscape.lean) proves that one
reaches every positive odd-over-odd rational for N = 8 or even
N ≥ 16. It proves descent to one under two explicit cover
hypotheses, including the neutral turn and escape from arbitrary
precision. The [checker](tools/certify_dyadic_escape.rs) verifies
the finite inequalities at N = 8, 16, 32, 64. Their interpretation,
the remaining endpoint classes and the complexity are paper proofs.

At [numerator four](audits/four-detour.md),
[Four.orbit](MatrixMortality/FourDetour.lean) proves exact membership
from 5/3 on positive odd-over-odd targets. It checks every detour
including the finite interval and small-column tables. The nine
progressions, count, language test and reduction are paper proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [algebraic thresholds](audits/algebraic-thresholds.md),
[GapBalance](MatrixMortality/GapBalance.lean) checks the transfer
of the Hessian weight, the difference across two separators and
the gap dichotomy given the strict lattice inequality.
[CyclicCuts](MatrixMortality/CyclicCuts.lean) checks the Fricke
identity. [TraceTail](MatrixMortality/TraceTail.lean) checks
commutator scaling and backward propagation of trace agreement to
a prescribed precision from limits and determinant estimates.
The spectral and arithmetic arguments are paper proofs.

For [the second eigenvalue test](audits/trace-barrier.md),
[TraceBarrier](MatrixMortality/TraceBarrier.lean) checks the cyclic
trace recurrence, both repeat estimates and the rank-one contact
induction. [CyclicCuts](MatrixMortality/CyclicCuts.lean) checks
the opposite orders of the two rank-one parts given the spectral
decompositions, and [ReversingRun](MatrixMortality/ReversingRun.lean)
the two quadratic gains and recurrence stop. The spectral arguments,
coding of cyclic words, termination and uniformity are on paper.
Astra 6.3, elicited by @eternalism_4eva.

For [height peaks](audits/height-peaks.md), [Peak](MatrixMortality/Peak.lean)
proves coprimality of cancellations when the two-block product is
primitive and the one-cut height bound from the divisor test.
[PeakWord](MatrixMortality/PeakWord.lean) proves inverse primitivity
and uniqueness of unrestricted hits for two determinant-seven letters.
[PeakForced](MatrixMortality/PeakForced.lean) constructs positive
endpoints forcing any word. `Peak.excursion` forces the fast letter
n times followed by the slow letter n times, with the primitive sum
height in the middle at least (9/7)ⁿ times the larger endpoint height.
[PeakRepeat](MatrixMortality/PeakRepeat.lean) proves separation by
area and the bound on an overlapping repeated block for full forward
readings of that pair. The spectral characterization for strictly
positive pairs without a common algebraic eigenline and the
[two-path algorithm](audits/two-rays.md) are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For the [count of long hits](audits/rare-hits.md),
[PeakLens](MatrixMortality/PeakLens.lean) proves the entrywise
growth estimate on nonempty products and divisibility of the
projected area by the leading entry at equal content.
[ShellGap](MatrixMortality/ShellGap.lean) proves separation
at a common target denominator, and [Pressure](MatrixMortality/Pressure.lean)
checks the binary covering estimate with both sets of weights.
The lattice count, exceptional sets, and algorithms are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [quadratic hits](audits/quadratic-hits.md),
[Ratchet](MatrixMortality/Ratchet.lean) proves both determinants,
the primitive heights, the entire unrestricted hit language between
register lines and the exact word length. The matching upper bound
and the polynomial-time algorithm are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [extremal words](audits/extremal-words.md),
[Counterflow](MatrixMortality/Counterflow.lean) checks the entropy
inequality for a finite joint law with bounded row support, the
sublinear resolution cost from block estimates with a common
conditional limit, and reconstruction from the two transported
vectors and the determinant. The dynamical arguments and the
[subexponential algorithm](audits/quiet-hits.md) are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [real overlap](audits/overlap-trace.md),
[OverlapTrace](MatrixMortality/OverlapTrace.lean) proves the
determinant change under shortening, the four-letter identity
and the bounds at a preserving stop and a mixed balance point.
The [finite elimination](tools/certify_overlap.py) is an exact
computation. For [the return to the input](audits/overlap-return.md),
[OverlapReturn](MatrixMortality/OverlapReturn.lean) checks the
six-letter obstruction trace and the real payment inequality for
all thirteen base steps at the two-prime stop. The reduction to
eleven groups, the spectral decision and the length bounds are
ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

For [one compact letter](audits/compact-letter.md),
[PrimeGap](MatrixMortality/PrimeGap.lean) checks the ball image
and exact collision criterion. [PrimePatch](MatrixMortality/PrimePatch.lean)
checks the three-slot alternative and the passage from two-copy
saturation to the graph at every length. The recurrence, local
normal forms and uniform saturation are ordinary proofs.
[ClockCompass](MatrixMortality/ClockCompass.lean) verifies the
lower bound under a second grading and the top-only coefficient
after a negative shift in the [real separation test](audits/clock-compass.md).
The orientation and semilinearity arguments are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[Crossed.two_counts](MatrixMortality/ClockLanguage.lean) proves the
[exact language identity](audits/crossed-clocks.md) for every binary
word on the two rational projectivities. The theorem includes signed
counts with nonnegative sum and both poles of the reciprocal;
`Crossed.source_language` characterizes all returns to the source.
The proof checks both prime observers and the real inequalities.
Astra 6.3, elicited by @eternalism_4eva.

[Crossed.minus_cut and plus_cut](MatrixMortality/ClockCut.lean)
prove the [exact pole tests](audits/clock-poles.md) on finite block
codes. `Crossed.minus_third` and `Crossed.plus_third` identify the
third bit and residual language in the other orientation.
Astra 6.3, elicited by @eternalism_4eva.

[Crossed.no_split](MatrixMortality/ClockSplit.lean) excludes
[reciprocals of address gaps](audits/clock-split.md) at every
normalized pair of positive depths. It allows both signs and
a multiplier invisible through four local digits. The passage
from eventually periodic addresses to those digits and from
arbitrary signed powers to the depths is on paper, as is the
application to successive transfers.
Astra 6.3, elicited by @eternalism_4eva.

[Crossed.Phase.gate](MatrixMortality/ClockPhase.lean) checks the
[twelve-point orbit](audits/clock-phase.md) modulo 181 and excludes
three of the five phases at either reciprocal. `Crossed.register_phase`
applies this to both signed targets with any written bias.
`Crossed.near_diagonal` decides incidence on eight diagonals per sign
at bias zero.
Astra 6.3, elicited by @eternalism_4eva.

[Spindle.decode_from](MatrixMortality/SpindleRack.lean) removes
two prescribed depths or stops at the actual source.
[Spindle.stack_iff](MatrixMortality/SpindleStack.lean) tests every
pair in a stack from zero. [Spindle.stack_order and grid_order](MatrixMortality/SpindleMatrices.lean)
give the [exact order](audits/spindle.md) between arbitrary stacks
and on the grid ℕ² for two strictly positive integer matrices.
Astra 6.3, elicited by @eternalism_4eva.

## Interval exchanges

For [nine intervals without a square](audits/nine-intervals.md),
[Squareless](MatrixMortality/Squareless.lean) proves the golden
rotation obstruction. [NineExchange](MatrixMortality/NineExchange.lean)
checks the ordered endpoints, permutation, translations,
genuine jumps, bijection, absence of connections and square-free
natural coding at every point. The estimates for all large numbers
of intervals are paper proofs. [SquareTrace](MatrixMortality/SquareTrace.lean)
proves the arithmetic contact criterion for a repeated block given
the two support inequalities, an area bound and a trace grid.
Astra 6.3, elicited by @eternalism_4eva.

## Two reciprocal moves

[Layout.transfer](MatrixMortality/ReciprocalTransfer.lean) equates
existence of an accepted word taking the dyadic launch point to 1 with
existence of a tiled string. The intermediate `Layout.mersenne` uses
only a product of two automatic-language candidates and one valuation.
The proof checks the [length cutoff](MatrixMortality/ReciprocalGate.lean),
[clock](MatrixMortality/ReciprocalClock.lean),
[nine-slot decoding](MatrixMortality/ReciprocalWindow.lean),
[window alignment](MatrixMortality/ReciprocalReader.lean) and
[actual column actions](MatrixMortality/ReciprocalFactors.lean).

This is a generic equivalence for [bounded alphabets and edge conditions](MatrixMortality/ReciprocalLayout.lean).
The [U2 instance, regularity and the one-reciprocal decision theorem](two_reciprocals.html)
are ordinary mathematical proofs. The Lean transfer does not assert that
arbitrary predicates supplied as a layout are regular or undecidable.
Astra 6.3, elicited by @eternalism_4eva.

## Rational subsets of the Collatz group

[Planar.Cusp.undecidable](planar/Planar/CuspEnd.lean) gives one fixed
regular language on x ↦ 2x, x ↦ (2x−1)/3 and x ↦ (3x+2)/4 for which
two predicates on natural N are undecidable. One asks for a word
sending −N to zero. The other asks for a word acting as translation
by N on **every** rational. `hard` reduces program halting to each.

- [Tagged](planar/Planar/Tagged.lean) proves that the sums of two
  finite sets of tagged marks determine the same set under the
  chain and track hypotheses. The weights use just 2 and 3.
- [CuspKeys](planar/Planar/CuspKeys.lean) spells the operations and
  inverse slopes. [CuspWash](planar/Planar/CuspWash.lean) proves
  both directions for the two erasing sweeps, including empty sweeps.
- [CuspTurn](planar/Planar/CuspTurn.lean) orders the recording walk
  even on wrong guesses. [CuspLoad](planar/Planar/CuspLoad.lean)
  identifies incidence at N = 324^(2ⁿ)+6 with U2 halting, using
  [the shared load transfer](planar/Planar/LoadPath.lean).
- [CuspLanguage](planar/Planar/CuspLanguage.lean) gives ordinary
  DFA regularity on the three physical letters. The group
  [identification](collatz_group.html#group) and [independent-slope
  extension](audits/two-prime-walk.md) are ordinary proofs.

This is not membership in the fixed positive Collatz slice PK.
Astra 6.3, elicited by @eternalism_4eva.

## Two planar letters with regular control

[RelayEnd](planar/Planar/RelayEnd.lean) proves `Planar.Relay.binary`:
for each integer p ≥ 2 a single regular language over U and J has
undecidable incidence at zero from −N and undecidable exact membership
of Uᴺ. `script_hard` reduces halting on input zero to both predicates.
These are [regularly constrained products](binary_rational_subset.html#result),
not unrestricted mortality.

- [RelayBinary](planar/Planar/RelayBinary.lean) instantiates the arithmetic
  with integer remainders modulo p¹⁰. The generalized certificate
  [classify_over](planar/Planar/ExactDivisions.lean) works with leading
  coefficients in any rational subring containing the tick base.
- [RelayExpand](planar/Planar/RelayExpand.lean) expands the pulse paths
  to a finite graph. [RelayCover](planar/Planar/RelayCover.lean) absorbs
  orientation changes in one bit, and [RelayWord](planar/Planar/RelayWord.lean)
  proves regularity independently of the query.
- [RelayStrike](planar/Planar/RelayStrike.lean) proves incidence, including
  the exact scale on a successful column. [RelaySubset](planar/Planar/RelaySubset.lean)
  converts this to equality on every rational column by a lower triangular prefix.

The [axiom snapshot](planar/Frontier.txt) covers the reduction. Enumeration
of accepted words for the upper bound is an ordinary mathematical argument.
Astra 6.3, elicited by @eternalism_4eva.

## Positive incidence modulo a level

[PrimitiveResidue](MatrixMortality/PrimitiveResidue.lean) proves that a
primitive residue has a canonical primitive lift and that equal residues
can be joined by a determinant-one matrix in the principal subgroup.
For a letter A and a positive level m, its normalized image modulo m
depends only on the primitive input modulo m·|det A|.

[ResidueOrbit](MatrixMortality/ResidueOrbit.lean) defines a Boolean test
over finite sets of colors. `test_of_mortal` makes every rejection sound.
`Joins.mortal_iff_test` gives exactness from pointwise hits between
primitive columns of each color. `mortal_iff_test` specializes this
when the monoid spells every determinant-one integer matrix congruent
to the identity modulo m up to nonzero scale.
The alphabet and ordered primitive source and target are arbitrary.
[UnrestrictedQuarter](MatrixMortality/UnrestrictedQuarter.lean) proves
`quarter_transitive` for translation and negative integral reciprocal,
including the two letters of the regular reduction after rescaling.
For the opposite sign, `mirror_passes` and `mirror_immortal` show that
all levels together can still miss a negative instance.

The [argument for an unspecified level and the conditional group
application](audits/positive-congruence-orbits.md) are outside Lean.
Astra 6.3, elicited by @eternalism_4eva.

[ShearTurn](MatrixMortality/ShearTurn.lean) proves that a change of sign
at every turn decreases the image of zero. `sweep` derives an entire
signed lower shear group from two tails and an appropriate path.
The [positive row construction](audits/positive-shear-tails.md) producing
that path and the application to dilation and rotation are ordinary proofs.
Astra 6.3, elicited by @eternalism_4eva.

[ShearLock](MatrixMortality/ShearLock.lean) uses two possibly
different matrices with the same nonzero bottom right entry.
Given the matches of the [translation criterion](audits/translation-tail.md),
`Match.tail` gives pure lower shears, `enclose` gives a translation of
either sign with two end costs, and `transfer` removes the costs for
any matrix whose padded form belongs to the auxiliary monoid. The
simultaneous prime-power construction and the decision tests are
ordinary proofs. Astra 6.3, elicited by @eternalism_4eva.

[TorsionFold](MatrixMortality/TorsionFold.lean) proves the two equalities
of word sets in the [rotation fold](audits/rotation-fold.md), up to nonzero
scale. Claude Fable 5.2 supplied the argument and order-four example;
Astra 6.3 supplied the order-six example and Lean verification.
[FourPeriod](MatrixMortality/FourPeriod.lean) proves `four_dilation`:
for every nonzero rational slope, a positive word doubles one or more
times about the selected rotation image of infinity. The deduction of
an algorithm for the order-four family is outside Lean. This decision
is by Astra 6.3. Elicited by @eternalism_4eva.

[ReturnPair](MatrixMortality/ReturnPair.lean) verifies the exact
four-letter affine return in D2-S29, the determinant of the fractional
reflection and a real interval mapped strictly inside itself at the
indicated endpoints. Return and interval proposal by Claude Fable 5.2;
explicit interval bounds and Lean verification by Astra 6.3. Elicited
by @eternalism_4eva.

## Decidable border and two rank-two queries

[`mortality_decidable`](MatrixMortality/Undecidability/MortalityDecision.lean)
proves `PrimrecPred` for M₁(k), M_d(1) and M₂(2). It uses the same
integer encoding and nonempty-word convention as the undecidability proofs.

The [orbit bound](MatrixMortality/PlanarOrbit.lean) is independent of the
rational trace. If f(n+2) = (p/q)f(n+1) − f(n) starts with integers a,b,
any first zero occurs by |a| + |b|. For reduced p/q with q positive the
primitive weights (u,v) start at (1,0) and advance to (pu−qv,qu).
A hit at n+1 gives ub = va. Outside the short periodic cases, either
|u| grows by at least one per step, or
q(u² + v²) − puv = q·q²ⁿ gives |u| + |v| ≥ qⁿ with q ≥ 2.
[`power_test`](MatrixMortality/Undecidability/PlanarDecision.lean) applies
the bound to the two parities using A²/det A. Singular A requires only
exponents 0, 1 and 2.

[`PlanarLift.triple_queries`](MatrixMortality/Undecidability/PlanarReduction.lean)
constructs two primitive-recursive functions from M₂(3) to M₃(2).
Every output letter has rank two, and the input is mortal iff at least
one output is mortal. A second singular generator leaves at most four
one-matrix orbit tests. Otherwise [first exit](MatrixMortality/ProjectiveIncidence.lean)
selects at most two generic instances. The [integer compiler](MatrixMortality/Undecidability/PlanarLift.lean)
also provides rank-two constant answers for the directly decided cases.
`spatial_of_planar` gives the conditional noncomputability result; the rank-(2,2)
case is not decided by this implication.

Orbit bound, decision procedures, first-exit formalization and integer
reduction: Astra 6.3, elicited by @eternalism_4eva. The [two-query
argument](audits/m32-two-query-genericization-2026-08-09.md) and the
generic reverse compiler are by GPT-5.6 Sol, elicited by @eternalism_4eva.

## Fully formalized nonplanar bounds

[Verification.Frontier](Verification/Frontier.lean) checks M₃(3), M₄(2) and the
[upward closure](MatrixMortality/Undecidability/MortalityFrontier.lean).
`MortalityProblem.enlarge` is a primitive-recursive reduction in both parameters:
pad by zero blocks and duplicate the first label. It requires a nonempty source
alphabet. The earlier constructions are checked by [Verification.Archive](Verification/Archive.lean).
Use `scripts/check.sh frontier archive` for both.

[SignedQueue.scalar32Reduction and mortality33Reduction](MatrixMortality/Undecidability/UniversalMortality33.lean)
target nonempty scalar zero reachability on two 3 × 3 integer matrices and mortality
on three. The [queue compiler](MatrixMortality/Echo/Source.lean) uses the fixed
Cocke–Minsky system. `Relay.binary` bounds the fanout, `Plate.exact_run` verifies
the packet addresses and `Beacon.initial_iff` passes to the binary queue.
`Match.force` recovers one whole cell from an arbitrary product and `Match.stop`
excludes premature termination. `Extinct.realize` needs no trailing waits.
`empty_ne` excludes the identity, and `triple_iff` checks the rank-one separator.
See the [arithmetic audit](audits/signed-queue.md). Astra 6.3, elicited by
@eternalism_4eva.

[SignedQueue.mortality42Reduction](MatrixMortality/Undecidability/UniversalMortality42.lean)
and `mortality42_not_computable` give the ordinary two-generator integer result.
In [Pendulum](MatrixMortality/Pendulum), `returns` handles gap zero separately,
`waits_iff` compresses at that gap, and `det` and `reflect` force extinction from
a singular plane map. Conversely `hits` supplies an arithmetic progression of
kernel slopes. `flex` controls input cost, `pole` handles denominators and `target`
solves the final congruence. `complete` erases the surviving line. `pair_iff`
covers unrestricted physical words. See the [audit](audits/four-state-mortality.md).
Astra 6.3, elicited by @eternalism_4eva.

### Archived binary construction

[UniversalNeary.mortality52Reduction](MatrixMortality/Undecidability/UniversalMortality52.lean)
and `mortality52_not_computable` have the ordinary five-dimensional integer target.
The [proof](MatrixMortality/FiveState) uses two exact return compressions.
`length_of_hit` forces the terminal positions to agree, and `match_of_hit` recovers
the source certificate. On the plane, `action_det` rules out every false positive.
`translation` constructs a word, not a group inverse. `mortal_of_hit` uses it to
erase the surviving line. `pair_iff` covers both exterior waits and pure clock words.
See the [audit and integer example](audits/five-state-mortality.md). Astra 6.3,
elicited by @eternalism_4eva.

## Upper-right corner

[SignedQueue.corner32Reduction](MatrixMortality/Undecidability/UniversalCorner32.lean)
targets `ZeroCorner` on two integer matrices of order three. The theorem
`corner32_triangular` certifies that both are upper triangular with nonzero
diagonal on every input. In [Corner](MatrixMortality/Corner), `Return.opening`
forces the first block, `double_overlay` rules out a concealed mark in the last,
and `return_iff` characterizes extinction. `Plate.tree_iff` loads the entire
input from one mark. The control matrices, including the input-dependent
radix, are primitive recursive by `Plate.wired` and `Wired.chart`. See the
[arithmetic audit](audits/triangular-corner.md). Astra 6.3, elicited by
@eternalism_4eva.

## Planar mortality

[Planar.Shuttle.planar_4](planar/Planar/ShuttleEnd.lean) fixes 3 nonsingular
integer 2 × 2 matrices and excludes a computable decider on the varying rank-one
integer matrix. Only its kernel line varies. `Planar.Shuttle.positive_reachable`
proves the same reduction for nonempty projective words. `Planar.Shuttle.initial_miss`
excludes the empty product. `Planar.Shuttle.inverse_interval` confines every
line reaching a target under any word to the chart [x:1] with 0 ≤ x ≤ 1.
The two-place [prefix check](planar/Planar/Net.lean) and
[parser theorem](planar/Planar/ParserSoundness.lean) establish the three admissible
spellings. The unrestricted matrix simulation of U2, divisibility tests and
primitive-recursive input map are in the
[frontier closure](planar/Frontier.lean). The [archive](planar/Archive.lean)
checks the 112, 121, 502, 5,285 and 5,421 endpoints independently.
Replay both with `scripts/check.sh planar`.

## Planar mortality with few generators: a point-orbit equivalence

[Program.mortal_iff_iterate](MatrixMortality/CoprimeBranches.lean) handles any positive
modulus *d*. On input *dt+i* (0 ≤ i < d), the map sends it to *aᵢt+bᵢ*; each nonzero
integer *aᵢ* must be coprime to *d*. An integer *n* reaches the specified integer *h*
in finitely many iterations exactly when the associated integer 2 × 2 family is mortal.
The alphabet is `Option (Fin d)`: *d* fixed controls and one rank-one matrix of image
(*h*,1) and kernel (*n*,1). At modulus four this uses **five matrices**. This is a
pointwise equivalence; it does not rely on the undecidability proof above. Astra, elicited by
@eternalism_4eva.

## Rational block reductions, 2026-12-08

`RationalBlock.isolated` proves exact digit recovery against unbounded nonnegative
competitors at a reduced rational radix. `RationalBlock.decode` and `encode` make
the complete guessed stream equivalent to a shifted tag history. No finite search
horizon is used. `ternary_mortal_iff_match`, `binary_mortal_iff_match`, and
`physical_mortal_iff_match` cover all words of the three rational families.

The primitive-recursive reductions `UniversalNeary.mortality34Reduction`,
`mortality43Reduction`, and `mortality62Reduction` have the standard integer targets.
Their `*_not_computable` theorems use the repository's verified universal source.
The [audit](audits/rational-block-mortality-2026-12-08.md) gives the formulas,
the exact six-state correction and an integer zero-word example. Run
`scripts/check.sh rationalBlock` for the scoped proof and transitive-axiom gate.

## M₈(2) undecidability, 2026-09-05

`Undecidability.UniversalNeary.mortality82Reduction` is a primitive-recursive reduction
from `CodeHalts` to mortality of two `8 × 8` integer matrices. Its converse covers every
nonempty physical word. `mortality82_not_computable` proves the standard decision predicate
noncomputable; `mortality8Plus_not_computable` covers every dimension `8 + extra`.
`Verification.M82` pins the exact endpoint types; `scripts/check.sh m82` runs its strict gate.

The asymmetric row preserves existence of a scalar zero, not the pointwise zero language.
`AsymmetricSeparatorRealization.wrongPhase_ne` excludes all wrong-phase zeros by
coprime-denominator suffix decoding and finite word commutation. `AsymmetricSeparatorCoefficients`
recovers every original witness with a leading toggle and absorbs the trailing toggle.
`AsymmetricSeparatorMortality` composes unrestricted return compression and the rank-one
interface. `AsymmetricSeparatorEffectivity` evaluates the same chart in effective fractions
and clears denominators; no rank test or basis choice enters the primitive-recursive map.

`ThreeStepRealization` verifies the `3+3+1+1` construction over commutative semirings,
including all return times and the nonzero transition eigenline. The asymmetric chart's
three uniform residual factorizations are now checked in `AsymmetricSeparatorRealization`.
`AsymmetricSeparatorRegularity`, `AsymmetricSeparatorMoments`, and `AsymmetricSeparatorTail`
prove regularity on the source slope range, the exact returns, and specialization to the
inherited paired data parameters. `TernaryPeriodic` proves that equality of periodic ternary
fractions is equivalent to finite block commutation, together with terminal-residue decoding.
The modules above compose these chart facts with the complete scalar converse and source.

## Asymmetric source prefix, 2026-09-05

`Undecidability.NearyCompiler.body_take_three` in `AsymmetricSeparatorSource.lean` proves
that every universal compiler body begins `bcb`. This supplies the source restriction in
the [eight-state asymmetric-return audit](audits/m82-asymmetric-return-2026-09-05.md).
The source prefix, unrestricted scalar converse, and integer endpoint are all consumed by
the completed eight-state reduction above.

## Recovered integration, 2026-09-04

`Undecidability/PackingProblems.lean` and `UniversalNeary.lean` now include explicit
primitive-recursive M₃(5) → M₆(3), M₁₂(2) reductions and their no-decider endpoints.
`FreeMonoidReturn`, `PeriodicReturn`, and `RankCensus` specialize interface compression
without unnecessary split hypotheses. `SkolemReduction` proves the rational companion
equivalence; it does not yet package a computable integer-problem endpoint.

The recovered decimal, swapped, cubic, transverse, and parabolic theorem boundaries are
recorded in [the reconciliation audit](audits/reconciliation-2026-09-04.md). The unfinished
leading-`b` certificate checkpoint is excluded. The aggregate `PadicTwoCounterWall` wrapper
was rejected as vacuous/assumption-packaged; its underlying independent obstructions remain.
No theorem here identifies all open cells with projective incidence.

## Frankl abundance theorem

Lean proves the following unconditional finite theorem at

```text
38234553336670271/100000000000000000
  = 0.38234553336670271
  > (3−√5)/2.
```

For every finite union-closed family of distinct Boolean vectors that is nonempty and not
`{∅}`, some coordinate occurs in strictly more than this fraction of its members. The
publication-facing declaration is `Frankl.unionClosed_exists_abundant_coordinate` in
`Frankl/AffineEntropyBridge.lean`. Its affine parameters are

```text
α=356069804374481/10000000000000000,    ε=10⁻¹⁸.
```

The proof is kernel-checked from the finite family to the scalar certificate. Its main layers are:

- finite Shannon entropy, conditioning, deterministic pushforwards, product laws, and the chain
  rule, including zero-probability fibers;
- independent and recursively dependent symmetric couplings with the prescribed marginals;
- the exact entropy bridge: Yu's strict one-coordinate affine inequality sums to an entropy gain
  for a union that remains supported on the original finite union-closed family;
- exact-mean lifting, fixed-mean concavity, one-moment support reduction, half-support
  elimination, orbit classification, and contraction to canonical objective families;
- analytic collapse of the diagonal family;
- a support-aware endpoint contraction on
  `1/4≤a≤38234553336670271/10^17, 0≤q≤1/2`, using support `max(a,q)` and conditional center

  ```text
  r=(a(1−2t)+tq)/(1+q−a−t);
  ```
- exact positivity of the saturated centered curve on `1−t≤y≤21/25`. Its third-derivative
  polynomial is monotone; this makes the second derivative unimodal, so rational logarithm
  enclosures at the two endpoints prove convexity on the whole interval. A 72-term rational
  enclosure at `y=670545261496963/10^15` supplies the strict supporting line;
- analytic domination of the `q=1` endpoint by `q=a`, which preserves the marginal law and
  independent entropy while decreasing the dependent entropy term;
- kernel replay of generated static certificates only on the low endpoint rectangle
  `0≤a≤1/4, 0≤q≤1/2`. The former residual high-`a` subdivision and `q=1` trace are gone.

The generated trace is ordinary proof data: every leaf contains a closed rational subdivision
term and a definitional equality that the proved checker accepts it. The Python/Arb program is
retained as an independent outward-rounded oracle, not as a Lean premise. No theorem uses
`native_decide`, an external declaration, a generated axiom, or another proof aperture.

An independently audited centered-endpoint factorization places the affine two-coupling wall in

```text
(0.38234553336670272114599300,
 0.38234553336670272114599301).
```

Thus the checked target is less than `1.2×10⁻¹⁷` below the analytic obstruction. This exact real
wall is not formalized and is not a premise of the rational theorem; its finite Arb enclosure and
written algebra are recorded in `audits/frankl-affine-wall-2026-08-10.md`.

The principal files are `Frankl/EndpointBoundary.lean`, `Frankl/SupportEndpoint.lean`,
`Frankl/CenteredEndpoint.lean`, `Frankl/FiniteEntropy.lean`,
`Frankl/ConditionalEntropy.lean`, `Frankl/FiniteCoupling.lean`, and
`Frankl/AffineEntropyBridge.lean`. The target remains compartmentalized: `lake build Frankl`
builds the Frankl library without building `MatrixMortality`; the repository-wide
`scripts/check.sh` intentionally runs both publication gates.

The Lean development verifies the complete computable source reduction and the matrix compilers:

```text
mathlib code halting at input zero
  ↔ halting of one fixed binary TM0 machine
  ↔ halting of one fixed finite-alphabet two-tag system
  ↔ a distinguished firing in one fixed cyclic-tag system
  ↔ halting of the emitted restricted binary-tag system
  ↔ solvability of the emitted binary four-letter GPCP instance
  ↔ mortality of the emitted five 3 × 3 integer matrices;

four-tile terminal equation
  ↔ restricted tag halting
  ↔ corrected binary five-pair PCP
  ↔ four-generator GPCP
  ↔ mortality of the emitted five 3 × 3 integer matrices;

four-tile terminal equation
  ↔ scalar zero reachability for three 4 × 4 integer matrices
  ↔ mortality of the emitted four 4 × 4 integer matrices;

four-tile terminal equation
  ↔ scalar zero reachability for two 6 × 6 integer matrices;

for each fixed deletion width β:
four-tile terminal equation
  ↔ scalar zero reachability for two (β+2) × (β+2) integer matrices;

mortality of the emitted five 3 × 3 integer matrices
  ↔ mortality of two 10 × 10 integer matrices
  ↔ mortality of two (10+n) × (10+n) integer matrices.

for Cook–Neary compiler-emitted bodies:
four-tile terminal equation
  ↔ mortality of two 9 × 9 integer matrices
  ↔ mortality of two (9+n) × (9+n) integer matrices.
```

The final `GPCP(4)`, `M₃(5)`, `M₄(4)`, `Z₆(2)`, `M₉₊ₙ(2)`, and `M₁₀(2)` constructors are
primitive recursive. Lean proves the corresponding many-one reductions and undecidability theorems
from mathlib's halting theorem. No external universality theorem, Neary's defective terminal-pair
converse, or Rote's long-block repair is assumed.

## Checked Scope

The universal source chain is executable. Lean reifies mathlib's partial-recursive evaluator as
one fixed finitely supported binary `TM0` machine, normalizes it to the read-state form consumed by
the Cocke–Minsky compiler, and emits a fixed finite two-tag system whose variable initial queue is
primitive recursive in the source code. Forward simulation reaches one last-labelled halt symbol
without reading it early; every terminating tag execution and every queue headed by that label
reflects source-code halting.

The one-hot cyclic compiler preserves that avoidance invariant and reflects every distinguished
firing. The Table 2 compiler then proves both directions for every emitted source: protected
execution gives halting, while its arbitrary-execution converse excludes spurious halting after
the semantic data are exhausted. Its body, padding, leading-`b` invariant, ternary arithmetic,
four-letter GPCP instance, five-matrix integer family, and effective nine-dimensional pair are
primitive recursive. The six fixed-endpoint `codeHalts_reduces_*` declarations and the padded
`codeHalts_reduces_mortality9Plus` family are complete computable many-one reductions; their
corresponding `*_not_computable` declarations are unconditional kernel-checked undecidability
theorems.

For deletion width `β`, body `B`, rules `b ↦ b` and `c ↦ B ++ [b]`, and initial queue
`B.drop (β−1) ++ [b]`, Lean proves under

```text
2 < β,    β−1 ≤ B.length,    β−1 ∣ B.length
```

that a word over Neary's four ordinary labels satisfies

```text
upper(w) ++ 10^β = lower(w)
```

if and only if the restricted tag system halts. The forward theorem accepts an arbitrary label
word. A zero-run automaton forces exact deletion-width blocks; prefix cancellation turns the
decoded history equation into lawful tag steps and stops at the first short queue.

The development also checks the fresh-marker fifth pair, fixed-length binary recoding,
primitive terminality, the ternary word-pair representation, the exact integer generators, and
the mortality converse for every nonempty word over all five labels. The four ordinary matrices
are nonsingular and upper triangular. The fifth is nonzero and has rank one over `ℚ`.

The exact Neary role pairs admit no rolewise macro factorization through an alphabet of
cardinality below four. The original theorem permits arbitrary unequal macro lengths and
noninjective role codes but assumes nonerasing target morphisms. A second paired-Parikh theorem
removes nonerasure entirely: empty or coincident macro words and nonunique decoding still factor a
nonsingular four-channel map through the physical alphabet, forcing at least four letters.
State-dependent spelling, nonfactorial overlap, an open residual, target recoding, and
solvability-only transformations remain outside the formal theorem.

For the `4 × 4` compiler, Lean checks the side-separating change of basis, agreement of each
rule/erasure pair on the complete upper-word plane, and the explicit four-dimensional paired-role
representation. A right-to-left transducer decodes every arbitrary control word, and a constructive
surjectivity theorem encodes every four-role word. The three control matrices have common first
column `e₁`, and the toggle is an explicit permutation matrix. Adding the nonzero rank-one matrix
`CL` gives four integer matrices. The unconditional outer-separator theorem proves the mortality
converse for every number and placement of separators, arbitrary singular controls, and zero
control-only or exterior blocks. The two data controls are singular; the toggle is an invertible
permutation matrix.

Lean also certifies exact minimality of the paired scalar series. Four prefixes and four suffixes
over `{b,t}` give reachable and observable determinants

```text
48u(13a−15),      12p(s−3),
```

which are nonzero for every deletion width `β≥3` and every body. A generic finite-Hankel
factorization therefore forces every exact rational realization to have at least four states.
The generic two-channel boundary-tax theorem proves that any exact diagonal bridge adds two more
states; its inactive row and column need only be nonzero. Consequently every exact diagonal
two-channel realization of the paired series has at least six states. These declarations say
nothing about another series with the same zero set or an off-diagonal bridge.

The paired phase-fracture core is also checked. Lean derives the four local rule/erase matrices,
their affine chart actions, both discrepancy shears, their nontrivial private scaling and mixing,
and the two exact commutators. A two-dimensional pencil of affine forms invariant under the
constant and radial commutators must forget the accumulator. This checks the algebraic rigidity
step in the linear-fractional line-image branch once equivariance supplies pencil invariance.
Independently of dimension, a same-zero realization whose erase-phase suffix target column after
`c`-prefixing is a scalar multiple of its prior column cannot coexist with a paired zero: a toggle
normalizes the phase without changing the coefficient, while the erase-`c` prefix forces distinct
first binary symbols and hence a nonzero source coefficient.

This does not make the full rational phase-fracture theorem Lean-checked. Zariski density of the
reachable phase orbit, extension to rational-map identities, the fixed field of private scaling,
and arbitrary-rational two-translation rigidity remain independently audited. The precise seam
is recorded in
[`m34-rational-phase-fracture-2026-08-06.md`](audits/m34-rational-phase-fracture-2026-08-06.md).

The history-sensitive escape is now checked on the exact boundary where it is valid. Lean first
refutes terminal-word uniqueness in general: at width three and body `bcbb`, two explicit,
distinct role words satisfy the complete terminal equation. The longer word appends a null
history after the deterministic execution has already halted. For every minimum-length body
`body.length=β−1`, a length deficit excludes any such extension, so the sole terminal word is
`R_c :: body.map erase`.

An injective nonzero-digit base-five code of role words then yields three explicit integral
control matrices. On every arbitrary control word their reachable column is exactly the decoded
role code, suffix-phase sign, and homogeneous unit. The resulting coefficient has precisely the
zeros of the paired compiler on every minimum-length body. An outer-product separator and the
unconditional separator theorem give four `3 × 3` integral matrices with a complete mortality
converse; the former rational rescaling and fixed-anchor proof have been deleted. Lean checks the
concrete instance `β=3`, body `bb`, code `92`, and control witness `ctbbt`. The data matrices are
singular, yet their semantic state retains an injective code of every decoded positive history;
singularity alone therefore supplies no positive collision. This does not prove `M₃(4)`: selecting
a terminal code is nonuniform on unrestricted source instances. The independently audited
full-product phase graph is recorded in
[`m34-history-fracture-2026-08-06.md`](audits/m34-history-fracture-2026-08-06.md).
The unconditional separator reconstruction and the exact surviving `M₃(4)` obstruction are
recorded in
[`m34-unconditional-separator-2026-08-07.md`](audits/m34-unconditional-separator-2026-08-07.md).

The nonminimum body `bcbb` is now closed exactly. Lean proves that its null histories are
precisely `(bbb,cbb)^k` and its complete terminal role language is `P₀Q*`. A second singular
three-state decoder maintains the most-significant-digit-first role code, suffix-phase sign times
`5^length`, and unsigned `5^length` on every control word. For

```text
κ=5443/15624,       α=5417371/9765000,
```

the affine row vanishes exactly on `P₀Q*`. The converse proves coprimality modulo `5⁶−1`, forces
the decoded length modulo six, rejects the empty word, and then invokes injectivity of the
base-five code. `bcbb_periodicCoefficient_zero_iff_paired_zero` identifies these zeros with the
paired coefficient on the complete control free monoid. Clearing the rank-one separator gives
four explicit integral `3 × 3` matrices, and
`bcbbIntegralFamily_mortal_iff_paired_zero` proves their arbitrary-product converse.

The adjacent body `bcbc` certifies the first branching wall. Lean checks two distinct
four-stroke null blocks of equal length and injectively concatenates them according to arbitrary
bit words. It now also proves the complete null grammar `(X(DZ)*F)*` and terminal grammar
`FD(X(DZ)*F)*` from a canonical residual path. The critical invariant is that every reachable
nonempty right residual is exactly `b`; the proof classifies entrances to the three live
residuals rather than using a false forward recursion.

The reported singular rational matrices are formalized through their complete raw-control state
recurrence. Lean proves both data determinants vanish, the toggle determinant is `−1`, canonical
stroke controls decode to the exact terminal histories, and every such control is a matrix zero.
The finite reverse-carry converse on malformed controls remains audited rather than kernel-checked.
Its reverse graph, descending dead-state certificate, and bounded cross-check are recorded in
[`m34-bcbc-singular-recognizer-2026-08-08.md`](audits/m34-bcbc-singular-recognizer-2026-08-08.md).
Accordingly, `zdim_ℚ(L₃,bcbc)≤3` is an audited fixed-instance result, not a theorem in this file.
The construction has source-fitted constants and does not weaken the uniform obstruction in
`G3-O04`.

A separate direct-mortality route now has a complete punctuation grammar. For arbitrary ordinary
matrices and any distinguished `S` satisfying `S²=uvᵀ`, Lean proves that the physical family is
mortal exactly when `vᵀH_zu=0` for some word `z` with no adjacent `S`. The proof recursively cuts
at an arbitrary punctuation square; it does not assume rank, invertibility, normalized boundary
vectors, or intended placement. For the side-normal Neary boundary, Lean checks the explicit
source-uniform rational matrix

```text
S=[[1,0,0], [−1/μ,0,0], [T/μ+1,μ,0]]
```

has square `(γ/μ)λ`, rank exactly two, and determinant zero. A `3×3` inserted Hankel section on
the contexts `ε,D_c,D_b` further proves that exact coefficient preservation on the complete
`R_bR_b`-free subshift forces the proposed `R_b` matrix to be invertible. This remains true after
arbitrary nonzero per-letter rescaling. The surviving obligation is precisely a word-dependent
same-zero representation on that subshift; see
[`m34-square-root-punctuation-2026-08-08.md`](audits/m34-square-root-punctuation-2026-08-08.md).

The first scalar-carry response to that branching is also closed. Lean checks a terminal control
and a same-length nonterminal near-fork, then proves a dimension-independent local collision law:
if `BBv=CBTγ` and `DZv=FXv` for the four stroke products, both controls reach the same state.
No same-zero representation can satisfy those identities. For the proposed rational phase-line
family, Lean strengthens the projective calculation to equality of the two full `3 × 3` control
products for every parameter `ρ≠−1`; no row or column repairs the false zero. Arbitrary singular
three-state dynamics need not satisfy the local identities and remain open. See
[`m34-near-fork-carry-collision-2026-08-07.md`](audits/m34-near-fork-carry-collision-2026-08-07.md).

For the `6 × 6` scalar compiler, Lean checks both explicit integer generators and a total
two-bit decoder on the complete binary free monoid. Complete pairs emit the four source roles;
an odd final bit preserves the coefficient. The decoder is surjective, the empty coefficient
is nonzero, and transposition plus word reversal gives two generators with common first column
`e₁`. The terminal equation is therefore equivalent to scalar zero reachability under both the
free-monoid and nonempty free-semigroup conventions.

For the scheduled binary compiler at deletion width `β`, Lean checks two explicit
`(β+2) × (β+2)` matrices. The input bit selects the tag letter; its position modulo `β`
selects deletion or rule semantics. A total decoder assigns a role to every bit, and the
coefficient identity holds for every binary word over every commutative ring. Reversed stroke
encoding is surjective onto every tile history. If a coefficient vanishes, the terminal-match
normal form forces a complete tile history, so `β` divides the binary-word length. At width
three and nonempty body, a symbolic `5 × 5` Hankel minor is nonsingular. Every exact rational
representation of the same series therefore has at least five states, matching the native
five-state representation.

For the `10 × 10` mortality compiler, Lean first checks a complete prefix transducer for the
code `0, 100, 101, 110, 111`. Its block-row theorem covers every binary word and every starting
prefix state. The word `00` synchronizes all four states, so mortality of the twelve-state
binary realization is equivalent to mortality of the normalized five-matrix source. Two shared
rows place both binary generators in a common ten-dimensional image. Explicit integral
embedding and retraction matrices prove the exact restriction and its converse, including any
new zero created by restriction. A generic zero-block theorem then preserves nonempty-word
mortality in every dimension `10+n`.

The changed-source `M₉(2)` audit has a separate checked boundary. The paired toggle is an
involution, so appending two toggles preserves the coefficient on every word. Absorbing one
toggle into the terminal column therefore preserves existential nonempty zero reachability in
both directions, without a terminal-grammar or invertibility premise. Lean also checks that the
shifted column and every data image have zero private rule coordinate, while the toggle and data
roles have ranks four and three respectively. Generic rank-product inequalities then prove that
an exact comb with a rank-four short leaf and rank-three depth-three leaf needs at least ten
states; the corresponding balanced layout needs at least eleven. This is a theorem about
direct-sum exact path products, not a lower bound for history-sensitive same-zero compilers. See
[`m92-trailing-toggle-prefix-tax-2026-08-30.md`](audits/m92-trailing-toggle-prefix-tax-2026-08-30.md).

The overlapping run-length architecture has a second checked boundary. For arbitrary ambient
transition `A`, input `U`, output `V`, interface, and finite time-coordinate selectors, Lean
factors the block-Hankel section of `VAⁿU` through the ambient state space. At deletion width
three and body `bb`, it checks the exact paired matrices `T,D_b,D_c` and a sparse `10 × 10`
minor for the moment sequence

```text
aT, bD_b, cD_c, P′, P′, … .
```

The minor has trivial kernel whenever `a,c≠0`, even if `b=0`; its determinant is therefore
nonzero. Any exact realization of these moments has at least ten states. The companion audit
reconstructs nonzero exact minors for all six orders of `T,D_b,D_c`. This does not constrain a
history-sensitive compiler that preserves only the zero set while changing the internal
moments. See
[`m92-run-length-transfer-hankel-2026-08-31.md`](audits/m92-run-length-transfer-hankel-2026-08-31.md).

Sparse role placement has a third checked boundary. After subtracting a constant rank-one tail,
four reversed time blocks expose four identical rank-three diagonal minors at any last
exceptional time `m≥3`; all strict lower blocks vanish. Lean proves that the resulting
`12 × 12` difference section factors through the ambient state space with one extra coordinate,
so every exact realization has at least eleven states. It checks suitable deviation minors for
each of `T,D_b,D_c` and their exact determinants. A separate arithmetic theorem reduces three
distinct positions either to this late case or to a permutation of `0,1,2`, where the `MM-O23`
certificates give ten states. The assembled conclusion is restricted to unchanged role moments
and a constant absorbed-separator tail. See
[`m92-sparse-transfer-hankel-2026-08-31.md`](audits/m92-sparse-transfer-hankel-2026-08-31.md).

The moving-tail extension compares two independently exact linear series. If dimensions `n,h`
realize series which agree after time `m`, and their last difference has a nonsingular
`3 × 3` minor, Lean builds all `m+1` reversed blocks and proves `3(m+1)≤n+h`. This permits a
nonconstant, arbitrary-rank tail but charges its exact realization dimension. The paired-role
corollaries show that `m≥3` and `h≤2` force `n≥10` whenever the comparison tail equals `P′` at
the exceptional time. See
[`m92-moving-tail-transfer-hankel-2026-08-31.md`](audits/m92-moving-tail-transfer-hankel-2026-08-31.md).

The consecutive one-state tail is closed separately. Lean checks an explicit sparse minor for
the exact sequence `aT,bD_b,cD_c,τP′,τ²P′,…` and proves it nonsingular whenever `a,c,τ≠0`, even
without assuming `b≠0`. Every exact ambient realization therefore has at least ten states. The
companion audit reconstructs nonzero exact minors for all six role orders and every nonzero
`τ`. See
[`m92-geometric-tail-transfer-hankel-2026-08-31.md`](audits/m92-geometric-tail-transfer-hankel-2026-08-31.md).

The changed-separator construction leaves the first three exact role values but changes the
rank-one tail row. Lean proves that `F_q(w)=ternaryCode(w)+q·3^|w|` is injective for `q<−3/2`,
derives that bound for `q=(K−3V)/(K−3)`, and proves pointwise zero equivalence for every paired
control word in both phases. It checks the complete `3+3+2+1` rational realization: the first
three returns are `T,D_b,D_c`, every later return is a nonzero geometric multiple of the tilted
separator, and a nonzero tail eigenline excludes pure-transition zeros.

The benchmark transfer series is also minimal within this exact architecture. For arbitrary
rational tail amplitude and eigenratio and every `q<−3/2`, Lean proves that
`T,D_b,D_c,λux,λτux,…`, with the benchmark column `u=(67,0,81,−1)ᵀ` and row
`x=(1,q,q,q)`, has no realization below nine states. Four explicit `9 × 9` minors cover the zero
tail, generic tail scale, and two exceptional-pivot branches. This does not constrain a compiler
which changes an early moment, uses several tail modes, or preserves only existential zeros. See
[`m92-tilted-geometric-tail-rank-nine-2026-08-31.md`](audits/m92-tilted-geometric-tail-rank-nine-2026-08-31.md).

A generic singular-return theorem retains both exterior waits by sandwiching any physical zero
with the output and input. It reduces pair mortality to the infinite return family without an
input/output splitting or exterior-kernel grammar. Nonzero return scalings and a right-inverse
relabel reduce that family to the four tilted roles, whose zero language is exactly the ordinary
paired scalar language.

The effective integer pair evaluates the same chart in primitive-recursive unreduced fractions.
A common nonzero denominator is multiplied across each generator's 81 entries, avoiding rational
normalization and gcd computation. Cook–Neary source bodies carry the required leading-`b`
invariant. Lean therefore checks a primitive-recursive reduction from code halting to `M₉(2)`
and proves that `M₉(2)` mortality is not computable. Explicit zero padding, finite reindexing,
and entrywise primitive recursiveness compose the same reduction in every dimension `9+n`. See
[`m92-changed-separator-transfer-2026-08-31.md`](audits/m92-changed-separator-transfer-2026-08-31.md).

Lean also constructs the canonical reachable-observable quotient around any internal physical
word whose product factors as `UW`. Its generators act on

```text
span{A_w im U} / {x : WA_wx=0 for every w}.
```

Mortality passes down to the quotient. Every zero quotient word `z` lifts through the entirely
physical repair word `ωzω`, so no parser or malformed-word hypothesis is present. The
zero-dimensional branch is mortal upstairs. The quotient is linearly equivalent to the span of
the flattened block-Hankel columns `q ↦ (WA_uA_vUq)_u`; its dimension is their rank and is no
larger than the state dimension of any exact realization. Independent nonzero rescaling of
matrix generators preserves mortality, which supplies the algebraic denominator-clearing step.

Lean further proves a generic full-algebra certificate for a physical rank-one word. If finitely
many left contexts send its column to a basis and finitely many right contexts send its row to a
dual basis, their physical sandwiches span every matrix unit. For the canonical paired-binary
six-state mortality family, sparse six-column and six-row context matrices are invertible for
every `β≥3` and every body. Their final pivots are integer expressions congruent to `3 mod 9`
because the rule-`c` lower word ends in `10`. The thirty-six physical products around the
canonical separator therefore span `M₆(ℚ)`. This excludes every exact invariant restriction,
quotient, and internal-word sandwich compression of that physical family to five states; it
does not exclude another family or a same-zero realization.

The exact-series interfaces now share one primitive:

```text
word ↦ output ∘ A_word ∘ input.
```

Scalar rational series are its one-dimensional specialization, and the internal-sandwich
predicate represents the same matrix-valued behavior. Lean connects full physical word span to
this interface: a nonzero input makes the reachable carrier top, a nonzero output makes the
unobservable carrier bottom, and every exact realization then has at least the ambient number
of states. These statements are
`quotient_finrank_eq_card_of_wordProductSpan_eq_top`,
`pairedBinaryMortality_exactSandwich_six_le_finrank`, and
`prefixAlgebra_exactSandwich_ten_le_finrank`.

The restricted ten-state prefix pair is now closed by the same generic theorem. Lean proves
`B₀³=uvᵀ`, constructs ten reachable columns and ten observable rows, and proves both context
matrices invertible throughout `β≥3`, `body.length≥β−1`. Its large reachability factors are
nonzero by the sharper congruences `P(3^β)≡8 mod 9` and
`Q(3^β,V_c^R−25)≡3 mod 9`. The resulting one hundred physical sandwiches span
`M₁₀(ℚ)`. This is [`MM-O08`](SALVAGE.md#mm-o08-full-algebra-prefix-pair), formalized by
`prefixAlgebra_wordProductSpan_eq_top`.

The changed-pair exact frontier is also narrower. For
[`MM-O17`](SALVAGE.md#mm-o17-factorized-binary-cross-ratio-wall), Lean proves that a
scalar-weighted factorization of four unit payloads through one binary face forces proportional
right quotients. It rejects all three pairings of the four ordinary Neary roles whenever the tag
body is nonempty; the body-dependent lower scale is strictly greater than `27`. A separate
three-phase module factors the four lawful word pairs positionally and checks the total cube's
failure: on the certified nonhalting source `(3,bbcc)`, six malformed vertices satisfy the
terminal equation. The complete prefix-tree rank classification and the singular-face reduction
from an exact cyclic separator are audited in
[`m92-factorized-cross-ratio-2026-08-30.md`](audits/m92-factorized-cross-ratio-2026-08-30.md).

The forced-rule bordered-companion residue is now closed by
[`MM-O18`](SALVAGE.md#mm-o18-forced-rule-companion-toggle-wall). Lean identifies the semantic
left derivative after the compulsory initial `R_c`, proves nonsingular reachable and observable
factors on four isolated-toggle probes, and certifies the resulting inserted-toggle Hankel
determinant. Adding the exact constant companion channel yields a `5×5` factorization through
the physical toggle. Its nonzero determinant makes that toggle invertible, so its cube has rank
five rather than two. The result allows arbitrary fifth-coordinate data couplings; it does not
address same-zero, setter, or scheduled compilers.

[`MM-O21`](SALVAGE.md#mm-o21-sourcewise-finite-probe-blindness) fixes the quantifier boundary.
Lean constructs, for every finite horizon, a guarded changed series with the same zero existence
as an arbitrary source series and coefficient one on every word inside that horizon. The
forced-`R_c` specialization preserves terminal-match existence while turning the complete
`MM-O18` probe matrix into the singular constant-one matrix. A second checked theorem proves
that no primitive-recursive, source-dependent finite probe cutoff can have the universal paired
zero answers. These are method boundaries, not a five-state realization.

[`MM-O22`](SALVAGE.md#mm-o22-six-guard-parser-rank-wall) closes that guard as a construction.
Given any original zero witness, Lean identifies a witness-dependent `7×7` Hankel section of
the six-guard series with `J₇-I₇`, checks the inverse `(1/6)J₇-I₇`, and proves that every
wordwise exact rational realization has at least seven states. The forced-rule specialization
applies on every positive-width terminal yes-source. This is a no-go for the guarded changed
series only, not for arbitrary sourcewise existence-equivalent series.
The rank-three binary campaign now has a checked structural core. A split finite-rank cut beside
a unit fractures every arbitrary binary word into its `VAⁿU` return product; a finite
block-Hankel section lower-bounds every exact realization of that matrix-valued sequence. For
two rank-two generators, Lean compresses every nonempty word to the adjacent-edge product
`VᵢUⱼ`. It also proves the converse geometric construction: four `2 × 2` edges agreeing on one
shared source line assemble into two `3 × 3` generators, and split incoming edges force both
generators to have rank exactly two. For the generic projective-incidence reverse construction
`αβ≠0`, Lean now checks the independent basis changes, the rank-one loop fracture, the complete
constrained-path grammar, and both mortality implications. Lean now also transports the unique
hard compatible one-loop edge stratum back to that compiler with intrinsic `β=1`; the audited
remaining edge-rank census gives `Mort₃^(2,2) ≡ₘ GPI₂`. `ProjectiveIncidence` now proves the
exact two-ray exceptional locus and rescales every generic instance to `α=β=1` while preserving
all word zeros. It also proves that the relative projectivity permutes every two-point common
bad set, forcing both labelled transitions to exit together. The checked positive first-exit argument
reduces arbitrary PI₂ to at most two GPI₂ queries. The surviving enemy is GPI₂ itself, not
genericization or the edge graph.

`ProjectiveCollatz` now checks an exact fixed-projectivity arithmetic benchmark inside that
enemy. The inverse maps `A(z)=2z` and `B(z)=(2z−1)/3` generate an integer `n` from `1` exactly
when shortcut Collatz reaches `1` from `n`. Lean identifies the inductive predecessor language
with the conventional forward relation and proves the arbitrary-word converse by permanent
negative 3-adic valuation after the first illegal odd predecessor. For every nonzero integer
target it then constructs unit scalar representatives with `α=β=1` and proves that normalization
preserves the complete zero language. See `R32-S37` and
[`audits/m32-collatz-incidence-2026-08-10.md`](audits/m32-collatz-incidence-2026-08-10.md).

The broader guarded-affine route now has an audited terminal normal form. Clearing an odd
denominator reduces rational 2-integral reachability to an integer parity map. The all-unit and
all-expansive slope strata admit explicit finite-box decision algorithms; every mixed stratum is
affinely conjugate, after accelerating the unit branch, to one signed generalized `ax+B`
Syracuse map. Macro multipliers and finite-chart telescoping reject direct radix-tag, FRACTRAN,
and affine-controller encodings. Only carry propagation against the fixed eventually periodic
2-adic word `−B/a` remains. This is `R32-S40`, retained without a duplicate Lean orbit API because
the existing p-adic gate, genericity theorem, normalization, and two-plane compiler already own
every formal matrix seam. See
[`audits/m32-binary-affine-syracuse-2026-08-11.md`](audits/m32-binary-affine-syracuse-2026-08-11.md).

The GPI₂ decision report reaches the same arithmetic core from group theory. An effective basis
change turns any projective incidence into intersection of the positive monoid with an explicit
upper-triangular coset in `GL₂(ℤ[S⁻¹])`, equivalently identity membership in a rational
subset. For the checked Collatz projectivities, the generated group is the rank-two affine cusp
`ℤ[1/6]⋊ℤ²`, and the target varies only as a translation tested against one fixed rational
subset. This independently kills the proposed Tits-alternative split: the obstruction already
lies in the metabelian branch, while the positive monoid itself is free. The reduction is
retained as audited `R32-S41`; no general rational-subset library or unproved decision oracle was
added to Lean. See
[`audits/m32-parabolic-rational-subset-2026-08-11.md`](audits/m32-parabolic-rational-subset-2026-08-11.md).

The finite-shadow attacks on this artery are now closed at their exact scopes. The generic Lean
module `FinitePositiveImage` proves that a submonoid of a finite group contains inverses and that
a group-generating set has full positive monoid closure. Applied to the Collatz cusp, this is
audited `R32-O21`: every finite ambient image sends `P={A,B}*` onto the whole image of `Γ₆`, so
`R=PK` fills that image and cannot exclude any target translation.

This failure is not peculiar to positive-coset saturation. `R32-O22` gives explicit shears
`A=U(3)`, `B=L(3)` and rays `p=[1:1]`, `q=[10:13]`. Lean proves by ping-pong that their
representation is free, `Stab(p)=1`, and `q` is outside the rational orbit. The checked
five-factor bridge and idempotent interpolation send `p` projectively to `q` in every CRT
component. Lean now also constructs the modular inverses, composite-ring CRT unit, unimodular
rays, and one witness for every positive modulus. Thus one generic free-orbit no-instance
survives every ordinary modulus.

The affine critical shell has a complementary checked obstruction. `PeriodicShell` composes an
arbitrary nonempty list of rational `5`-unit affine scales, constructs its explicit rational
fixed point, proves that point is a `5`-adic unit, and propagates unit membership backward to
every phase. `shellPeriodicCycle` specializes this to every nonempty finite wait schedule of
`T_m(u)=(1+3u(2/3)^m)/5`. The infinite-completion theorem, exact finite-precision transition
calculation, rational-source aperiodic forward construction, and density and single-wait
rigidity of period-one points remain audited strengthening under `D2-O02`; they introduce no
unproved Lean dependency. The checked repeated-schedule theorem proves that each repetition
subtracts the schedule length from the `5`-adic valuation of displacement from its periodic
point. A distinct rational source can therefore repeat a fixed schedule inside the unit shell
only a computably bounded number of times. Exact target and accepting-exit reachability from a
specified rational source, rather than rational realization or fixed-block pumping of shell
paths, remains the benchmark seam.

The same module now exposes the complementary `2`- and `3`-adic wall skeleton as checked
`D2-S03`. For `T_m(u)=(1+3u(2/3)^m)/5`, a negative transported valuation is exactly
`v₂(u)+m` or `v₃(u)+1−m`, while a positive transported valuation gives a unit output. A
simultaneous `2`/`3`-unit output therefore confines `m` to
`−v₂(u)≤m≤v₃(u)+1`. When both transported valuations are negative, their sum rises by exactly
one independently of `m`. These are one-step restrictions, not a finite-state decision theorem:
mixed-sign histories and equality-wall cancellation remain live.
`MixedPrimeDebt` resolves the valuation topology of genuinely varying schedules inside the
negative `3`-adic chamber. For a rational carrier `c` with `v₃(c)=0`, write `u=c/3^d`. Every
step which remains at positive depth has the exact recurrence

```text
d' = d+m−1,      c' = (2^m c+3^d')/5.
```

The only chamber exit is `d=1,m=0`. Conversely, a target `c'/3^d'` has one distinct debt
predecessor for every wait `m=0,…,d'`, with depth `d'+1−m` and carrier
`(5c'−3^d')/2^m`. If the target carrier is additionally a `5`-adic unit, every predecessor
carrier is a `5`-adic unit, so the whole fan is legal in the critical shell. Arbitrary
debt-safe schedules satisfy the checked Łukasiewicz balance
`d_end+length=d_start+sum(waits)`. Their slope is fixed by the two depths and the length; two
same-length bridges between the same depths which collide at one source are already the same
affine map globally. This moves all within-length point collisions back to the affine-kernel
problem. It does not bound the reverse tree: its exact fan has width `d'+1`, and cross-length
carrier equality remains open.

The cross-length collision itself now has a checked normal form. Every nonempty schedule has
both slope and intercept of `5`-adic valuation `−length`. Two unequal lengths therefore have
different slopes and collide at exactly

```text
u=(b_right−b_left)/(a_left−a_right).
```

Unequal valuations force both numerator and denominator to the negative larger length, so this
unique collision source is automatically a `5`-adic unit. Source-shell exclusion cannot prune
cross-length collisions. The common target is exactly

```text
y=(a_left b_right−a_right b_left)/(a_left−a_right),
```

and it is a `5`-adic unit exactly when the numerator determinant has valuation
`−max(left.length,right.length)`. Since its two terms begin at valuation
`−left.length−right.length`, this is an exact cancellation demand of the shorter length. For
debt-safe bridges between common endpoint depths with lengths `n` and `n+1`, the slope ratio
is forced to `2/5`. Writing the cleared rational offset as `C_w=5^|w|b_w`, Lean proves

```text
C_(m::w)=3^|w|(2/3)^sum(w)+5C_w,
y=(C_long−2C_short)/(3·5^n),
y is a 5-unit  ↔  v₅(C_long−2C_short)=n.
```

This is an exact adjacent-bridge carry law, not a decision procedure: the offset recurrence still
has unbounded length and varying exponents. Acceptance is not automatic. The debt-safe pair
`[4]` and `[0,5]` runs from depth two to depth five and collides at `2/9↦55/243`, whose target has
`5`-adic valuation one. Fixed-source equality is nevertheless saturated by an exact parametric
family. For every `m≥0`, the bridges

```text
[1,m+2]  and  [3,1,m]
```

run from depth one to depth `m+2` and both send `43/24` to
`(11(2/3)^m+9)/45`. For `m=10k`, Lean proves the cleared numerator
`11·2^(10k)+9·3^(10k)` has `5`-adic valuation exactly one, so the target is a unit. One rational
source therefore supports infinitely many accepted chamber-contained cross-length collisions
with unbounded waits. The target formula is injective in `m`; no fixed target occurs twice, and
fixed-target intersection with this ray reduces to testing its sole valuation-derived candidate
`m=max(0,v₂((45y−9)/11))`. Every target on the ray also satisfies the complementary endpoint
pole `v₂(1−2y)=0`, which is the normalized form of `v₂(6y_original−15)=0`. Thus the family lies
inside both unresolved endpoint shells, although it does not decide reachability outside this
one ray. Its first exit extension is exact as well. If `u_k` is the accepted `m=10k` target and
`E(k,r)=T_r(u_k)`, then every `E(k,r)` has `5`-adic valuation `−1`; a further tail of length `ℓ`
has valuation `−1−ℓ`. The displacement identity
`75E(k,r)−15=(2/3)^r(9+11(2/3)^(10k))` makes the surface injective and reduces fixed-target
membership to two explicit valuation-derived equality tests, separating the exceptional
`k=0` carrier from `k>0`. Thus neither the collision ray nor its first exit block has an infinite
fixed-target fibre. For every later tail, Lean recovers its length as
`max(0,−v₅(y)−1)` from the prescribed target and identifies the full fixed-source schedule as a
regular-control word with exactly three more shell blocks. The audited prescribed-translation-
count algorithm therefore decides the entire controlled continuation cone. The suffix bound is
in fact independent of this family: every nonunit step from any `5`-adic unit is zero, has
valuation `−1`, or has positive valuation. A zero or positive exit reaches valuation `−1` after
one further block. Hence every nonempty suffix to a fixed target has valuation `−1−ℓ` or `−ℓ`,
and its length `ℓ` is one of two explicit consecutive candidates. Arbitrary post-exit scheduling
is therefore decidable pointwise; the infinite benchmark seam is the set of pre-exit shell
prefixes and their exit images. Exact accepted examples also show that the debt chamber's one-bit
carrier residue is saturated: `[1]` and
`[1,1]` collide at `1/3↦1/3`,
while `[1]` and `[1,2,0]` collide at `19/42↦8/21`; their carrier orientations modulo three are
opposite, and both sources and both targets are `5`-adic units.

The real exterior is decidable. Every shell block preserves `[1/5,1/2]`; above `1/2` and below
`1/5`, the zero-wait block is extremal and contracts distance toward `1/2` by `3/5` per block.
Lean turns the resulting envelope into an explicit rational-search bound on schedule length.
The audited prescribed-count algorithm decides every smaller length. Thus real monotonicity leaves
exactly the closed recurrent target interval `[1/5,1/2]`; it supplies no further bound inside.
Indeed every rational `5`-adic unit target in `(1/5,1/2]` has a rational unit predecessor there.
Lean iterates this construction to produce guarded predecessor schedules of every prescribed
length. The source varies, so the remaining question necessarily couples both fixed endpoints.
Inside the trap, however, every fixed target has predecessors at only three consecutive waits.
Lean computes their maximal wait, reduces fixed-source one-step reachability to three equality
tests, and proves the width sharp. The reverse survivor is therefore a locally finite ternary
tree; only its unbounded depth remains. The deepest branch realizes every sufficiently deep band
and normalized mantissa. A period-fifty residue calculation exhibits guarded resets from source
depths `50k+50` to target depth four at fixed wait two, so depth and unit status do not form a
finite quotient. The same deep states are reached from the fixed real-trap source `2/9` at waits
`50k+48`; their targets are distinct.

Target depth itself is now eliminated from the fixed-endpoint seam. Lean proves that raising a
normalized target band and the final wait by the same amount preserves exact equality. For every
base depth at least two, the nonempty predecessor set is therefore unchanged by arbitrary upward
depth shifts; the reverse direction subtracts the shift from the final wait, whose nonnegativity
follows from the sharp three-wait window. Unit acceptance is periodic under depth shifts by ten.
Consequently every guarded nonempty fixed-source query reduces to depths `0`, `1`, or one of the
canonical representatives `2,…,11`, while retaining the exact rational mantissa. The surviving
unbounded object is the mantissa address, not Archimedean target depth.

That address is now exact. A target `U(d,μ)` has only the three predecessor candidates `μ/2`, `μ/3`, and
`2μ/9`; their waits are `d`, `d−1`, and `d−2`, with the last branch present exactly when
`μ>9/10`. For a reduced unit mantissa `a/b`, Lean expresses the normalized lower predecessor
through the centered numerator `N=10a−9b` and proves `gcd(N,b)=gcd(2,b)`. Odd denominators and
denominators divisible by four therefore have rigid two-adic updates. The sole secondary wall is
`b=2c` with `c` odd, where every remaining cancellation is exactly `v₂(5a−9c)`. Both the full
two- and three-adic transition formulas are checked. The wall supports an explicit infinite
guarded fixed family: for every `d≥7`, the reduced mantissa
`μ_d=3^(d−1)/(10·3^(d−3)−2^(d−1))` satisfies `9/10<μ_d≤1`, `v₂(b_d)=1`, centered
residual value `d−2`, and `T_(d−2)(U(d,μ_d))=U(d,μ_d)`. Lean also proves that every
repetition of this lower wait fixes the state and preserves every five-adic shell guard. Thus no
uniform strict height, odd-part, or centered-valuation descent can cross all lower branches. The
family is the exact secondary-wall coordinate of the singleton cycles previously known from
`PeriodicShell.shellPeriodicCycle`, not a new periodicity phenomenon.

Consecutive recurrence on that wall is finite. For a reduced unit transition
`a/(2c)→a'/(2c')`, exact cancellation gives `c=3^k c'` for some bounded `k`; every successor
therefore lies in the explicit rectangle `a'≤2c`, `c'≤c`. Lean proves that the lower-wall
transition witness has the computable depth `v₂(5a−9c)+2`; the relation is functional, and every
infinite wall-only orbit is eventually periodic. Lean also identifies the preceding fixed family
as terminal singleton components, preserves the five-adic state guard, and pairs every successor
with its canonical depth in the twelve-class product.
Thus an unbounded nonperiodic component cannot remain inside the secondary wall; only exits and
returns through the other reverse strata survive.

The first excursion stratum is terminal. Lean gives exact normalized coordinates for the upper
and middle predecessors and proves that a reduced denominator divisible by four remains divisible
by four under all three branches. The outgoing two-adic values are explicit, not bounds. It also
splits every lower-wall exit into value at most `−2`, exactly `−1`, or nonnegative value according
to whether `v₂(5a−9c)` is below, at, or above the canonical wall depth. Thus under-cancellation
can never return; only wall-preserving upper steps and over-cancellation into an odd denominator
remain.

The same module now exposes the complementary `2`- and `3`-adic wall skeleton as checked
`D2-S03`. For `T_m(u)=(1+3u(2/3)^m)/5`, a negative transported valuation is exactly
`v₂(u)+m` or `v₃(u)+1−m`, while a positive transported valuation gives a unit output. A
simultaneous `2`/`3`-unit output therefore confines `m` to
`−v₂(u)≤m≤v₃(u)+1`. When both transported valuations are negative, their sum rises by exactly
one independently of `m`. These are one-step restrictions, not a finite-state decision theorem:
mixed-sign histories and equality-wall cancellation remain live.

`MixedPrimeKernel` now owns the raw `D,T` affine kernel. It checks the published shortest
length-27 relation, an infinite family of distinct equal-map pairs at every odd length
`29+2k`, and three independent length-30 relations. The former isolated length-29 relation is
the `k=0` member; `k=1` captures one of the seven relations found by the length-31 census.
`PeriodicShell.shellRun_eq_wordAction` proves the exact `z=5u` conjugacy from raw words to shell
schedules. The two schedule boundaries of the published relation are then factored in Lean as the
single raw context `T D^last _ D^first`; the apparent two-parameter schedule family is not a
family of new relations.

The odd raw family also lifts uniformly to the guarded shell. Exact schedule factorizations give
`shellRawWord_kernelOddScheduleLeft/Right`; `kernelOddScheduleContextGuard` proves equal guard
domains in every schedule context, and `kernelOddScheduleCycle` supplies a common rational
all-unit cycle for every pump depth.

`MixedPrimeNormalization` proves that this is exact normalized semigroup nonfreeness. The raw
action is realized by invertible homogeneous matrices; every odd-family pair has equal matrix
products and equal letter multisets, so arbitrary independent scaling of `D` and `T` preserves
the relation. The generic theorem
`MixedPrimeNormalization.groupPump_eq_of_zero_one` also shows that the `k=0,1` instances force
the entire odd family in any group-valued interpretation. This is a
cancellative pump only: the relations preserve length and letter content, and no fixed-source
reachability bound follows.

`shellRun_benchmarkRelation` proves global affine equality of the two published schedules;
`benchmarkRelationCycle` proves that their explicit periodic points coincide and every phase of
both cycles is a `5`-adic unit. The generic `shellPrefixesUnit_iff` identifies all-phase legality
with final-output unit membership; `benchmarkRelationContextGuard` therefore proves that the
relation preserves every intermediate shell guard in every word context. The source and
block-order translation are recorded in
[`cassaigne-nicolas-2012-semigroup-freeness.md`](references/cassaigne-nicolas-2012-semigroup-freeness.md).

Rewrite-system completion is now exact audited mathematics. With `D<T`, every checked rule is
oriented from its lexicographically larger side to its smaller side; equal length makes
termination immediate. The five-rule basis has `45` nonjoinable proper critical overlaps and is
not confluent by itself. Adjoining those `45` branch pairs yields a `50`-rule system with no
inclusion ambiguities and `450` proper overlaps, all joinable. The critical-pair lemma and Newman's
lemma give a finite convergent presentation of the congruence generated by the five rules. The
independent certificate stores every critical trace and canonical normal form in
[`certify_mixed_prime_completion.py`](tools/certify_mixed_prime_completion.py).

Exact enumeration of all raw words proves that the five-rule congruence accounts for every affine
collision through length 30; seven independent collisions appear among the `2^31` words of length
31. One is the formal index-one odd-family member; six remain computational. Unique completed
normal forms prove that every positive-depth odd-family relation lies outside this congruence.
The exact enumerator and small-radius cross-check remain in
[`audit_mixed_prime_kernel.rs`](tools/audit_mixed_prime_kernel.rs); its self-check and the finite
completion certificate are part of the canonical gate, while the multi-billion-word census is
not. The presentation is complete for the generated congruence, not the affine kernel.
Fixed-source point collisions add a separate stabilizer problem. See
[`audits/m32-gpi2-residue-blindness-2026-08-30.md`](audits/m32-gpi2-residue-blindness-2026-08-30.md).

ReturnSquare instantiates the rank-`(3,2)` reduction. Lean proves the closed return matrix,
split interfaces, exact cut rank, internal rank-one zero-wait return, unit positive returns,
complete physical mortality equivalence, reachable and observable determinants, and the
one-return/long-word dichotomy. A discriminant trapped between parity-compatible neighboring
squares excludes every bridge of two positive returns. The reversible stack variant has a
nonsingular `4 × 4` block-Hankel section, so no exact three-state return realization can perform
that literal push/pop operation.

The stronger quadratic-pencil no-go is also checked over every linear ordered field. Three
singular coefficient modes `C₀+tC₁+t²C₂` cannot projectively exchange `t` with `κt²`; all three
coefficients are forced to zero. Requiring exact squaring at both scales `t` and `qt` instead
forces the pencil to be a scalar linear polynomial times `diag(t,1)`, hence blind scaling rather
than verification.

The projective wall is checked without affine-chart pole assumptions. For `c=−d`, define

```text
s_d(t)=(d−1)t²+1,       β_d(q)=q/s_d(q).
```

If `q≥2`, `t≥q`, and `d>1+(q−1)/q²`, the homogeneous double cone representing slopes
`(0,β_d(q)]` is backward invariant under the return at scale `t`, for either vector sign.
Pulling a zero bridge through all returns would place `[1,1]` in that cone although
`β_d(q)<1`. Lean therefore proves immortality throughout this outer negative half-line, as well
as throughout `c≥0`.

The arithmetic classification is now complete whenever `q` is a prime power. The normalized
bridge polynomial has constant coefficient `T` and leading coefficient `±T²`. Rational-root
support confines every positive root to one prime. The corpus proves the required
Bang–Zsigmondy theorem for every base greater than one above exponent two, handles its
`(2,6)` exception explicitly, and uses fixed- or two-ray finite quotient certificates under the
general sieve [`R32-M02`](SALVAGE.md#r32-m02-finite-quotient-sieve) to
exclude every nonresonant reciprocal. Thus prime-power ReturnSquare is mortal exactly at
`c=−q⁻ᵐ`.

The arbitrary-composite residue is now primewise rigid on its numerator side. Every nondegenerate
bridge zero has canonical numerator dividing `q^E` and denominator dividing `q^(2E)`. If its
word is `[h] ++ tail` and `vₚ(d)>0` for a prime `p∣q`, then Lean proves
`tail≠[]` and `vₚ(d)=vₚ(q)·waitExponent(tail)`. Positive valuations at all base primes
therefore share one exact word-determined exponent.

The full fraction `d=A/B` now has an exact homogeneous dual recurrence. After clearing `B`,
transpose and a fixed diagonal gauge turn every bridge into the reversed product of

```text
H_t = [(B−A)t²−B   AB]
      [−t            Bt]
```

from `(A,1)` to the target line `R=BS`. This equivalence retains all common factors and every
word-order convention. At a prime dividing `B`, the unique predecessor of the target line has
valuation `a−min(2b,a)` for `a=vₚ(B)` and `b=vₚ(t)`, except at the sole critical equality
`a=2b`; at equality, its valuation is still nonpositive whenever the affine predecessor is
defined. For `t=q^(w+1)`, this is the exact word-visible tax `2(w+1)vₚ(q)`. Positive denominator
depth survives one terminal pullback only above that tax. Later shell re-entry and cross-prime
common content are not controlled primewise by these lemmas. `R32-S44` through `R32-S53` are
strict local obstructions, not the arbitrary-composite classification. The global real descent
below closes the pure-denominator branch without resolving those residue dynamics individually.
The two-coordinate interface does not reduce to finite-alphabet `M₂(3)` because every scale
`qⁿ` remains a distinct return letter.

The inverse shell law is now recurrence-wide. For a target coordinate `s`, the unique inverse
branch is

```text
B(st−A)/(st+(B−A)t²−B).
```

At a denominator prime, write `a=vₚ(B)`, `b=vₚ(t)`, and `x=vₚ(s)`. If `x+b<0`, Lean proves
that the predecessor returns to depth `a`. If `x+b>0` and the three valuations `x+b`, `2b`, and
`a` are pairwise distinct, its depth is exactly `a−min(x+b,2b,a)`. Hence the only local
valuation ties are `x=−b`, `x=b`, `x=a−b`, and `a=2b`. The surviving denominator problem is
the residue and common-content dynamics on those four moving walls, not an arbitrary valuation
assignment. Each wall now has an exact normalized residue law. At `x=−b`, the denominator is a
unit and the predecessor depth is `a+vₚ(st−A)`. At `x=b` and `x=a−b`, removing the common `B`
leaves one displayed residual denominator whose valuation is the negative of the predecessor
depth. At `a=2b`, the normalized critical residue has nonnegative valuation and the only further
tie is one explicit sum. Lean also checks a nonresonant five-return zero at `d=3/4` using only
even scales; its inverse orbit crosses both `x=−b` and the critical wall. Together with the
earlier arbitrary-scale fractures, this shows that none of the four walls, nor common prime
content alone, forces resonance. Common powers of one base remain unclassified.

The denominator-cleared physical cut now supports fractional finite walls without assuming
`A=1`. In every prime quotient where `q=1`, mortality forces `B=A`; where `q=−1`, it forces
`B=±A`. Consequently every prime factor of `q−1` divides `B−A`, while every prime factor of
`q+1` divides `B−A` or `B+A`. These word-independent cyclotomic conditions eliminate fraction
assignments before inverse-wall search. They do not classify higher-order reductions of `q`,
whose projective action need not remain on the two signed rays.

Common-geometric exact centers now have a complete local classifier. A denominator-center state
`B/qⁿ` maps to `B/q²ⁿ`; a consecutive center chain therefore uses exponents `n,2n,4n,…` and
reaches the terminal coordinate `Aqʰ` only when `A/B=q^(−h−2ᵏn)`, already a one-return
resonance. The zero critical residue is also excluded from every mortal fraction in a fixed-ray
quotient where the numerator and denominator are not both zero: the residue forces `A=0`, while
mortality forces `B=A`. Nonzero residue transitions and center re-entry remain open.

The first center re-entry parity is also checked. A zero equal-scale residue maps to
`A−t²(A−B)`. Requiring the next scale `r` to be an exact denominator center gives
`(rt²−1)B=r(t²−1)A`. In an odd prime quotient with `q=−1`, `t²=1`; if the exponent of `r` is
odd, the equation forces `B=0`, and the signed mortality law then forces `A=0`. Thus a reduced
mortal fraction can take this immediate re-entry only at an even exponent.

The head wait now separates without affine normalization. The explicit adjugate of each
fraction pullback moves across the alternating form, so a tail word determines one homogeneous
state `(R,S)` and the full bridge is zero exactly when `R=Aq^(head+1)S`. If
`vₚ(A/B)=k vₚ(q)>0`, the positive-valuation synchronization theorem forces the tail's complete
wait exponent to equal `k`. Hence positive-numerator branches reduce to finitely many weighted
two-coordinate tails followed by one exact base-power membership test.

The pure-denominator adjugate recurrence now has its first complete finite chamber. For
`tail=first::rest`, `E=waitExponent(tail)`, and `E′=waitExponent(rest)`, its integral state obeys

```text
S=(−1)^|tail|q^(2E)+Bu,       R/B=(−1)^|tail|q^(2E′)+Bv
```

with integral corrections. At a prime with `r=vₚ(q)>0` and `a=vₚ(B)>2Er`, an incidence
`R=qʰS` forces `a=(h+2(first+1))r` and `2E′<h`. For the physical bridge `h=head+1`, so the head,
first tail wait, and remaining tail weight range over a finite set. Pure-denominator candidates
outside this certificate are simultaneously shallow: `a≤2Er` at every denominator prime. If
two primes are deep, cross multiplication of their two exact exponent laws forces
`vₚ(B)v_ℓ(q)=v_ℓ(B)vₚ(q)`; unequal normalized depths exclude the jointly deep branch.

The next shell is finite too. If `E′=waitExponent(rest)` satisfies `2E′r<a`, then either the
complete tail is deep or the physical head obeys `head+1≤2E′`. For fixed rest state `(U,V)`,
the first tail scale `t` satisfies `t∣B(q^(head+1)−1)V`; coprimality sharpens this to `t∣BV`.
The rest state cannot vanish. If `V=0`, the bridge forces the one-return resonance
`B=q^(head+1)`; otherwise the nonzero divisor `BV` bounds `t`. Hence every bridge with one
proper-rest-deep prime is decidable by finite enumeration. The remaining chamber has common
factor `B` in the proper-rest state at every denominator prime.

That remaining pure-denominator chamber is now finite by a global real argument. For `B≥2` and
`t≥4`, the affine inverse

```text
P_t(s)=B(st−1)/(st+(B−1)t²−B)
```

maps `[-1,∞)` into itself, satisfies `P_t(s)>1` exactly when `s>t`, and then obeys
`P_t(s)≤s−t+1`. The homogeneous adjugate tail has positive lower coordinate and affine ratio
equal to the iterated predecessor run. A bridge zero therefore gives the exact identity
`Run=q^(head+1)` and the summed bound

```text
q^(head+1)+Σ_wait∈tail(q^(wait+1)−1)≤B.
```

Consequently every tail scale is below `B` and
`q^(head+1)+|tail|(q−1)≤B`. This closes the shallow common-content throat as a finite search;
no p-adic cancellation hypothesis enters the proof.

The two finite certificates now assemble into a uniform decision procedure. For a reduced
positive fraction `d=A/B` at `q≥4`, the implementation splits as follows. The fraction `1` is
the exact zero-power resonance. If `A=1<B`, every zero lies among words of length below `B` with
all waits below `B`. If `A>1`, the executable prime `minFac(A)` either lies outside the support
of `q`, which the rational-root theorem rejects, or has positive valuation. In the supported
case Lean enumerates the finitely many `W≤vₚ(d)` satisfying
`vₚ(d)=Wvₚ(q)`, then every tail of wait exponent `W`. For the exact integral adjugate state
`(R,S)`, mortality forces `R=Aq^(head+1)S`; nonvanishing gives `q^(head+1)∣R`, hence
`head<|R|`. This computed coordinate supplies the final head range. Filtering the resulting
finite word set by exact bridge evaluation is equivalent to physical mortality, and Lean
constructs a `Decidable` term from that equivalence. ReturnSquare is therefore closed as a
decision problem; resonance-only classification at composite bases remains a finite question.

The pure-denominator classifier now has a quadratic resonance-only chamber. If the rightmost
tail scale is `τ=q^(last+1)`, its terminal inverse is strictly below `B/τ`. Applying global
descent to the proper tail yields

```text
τ(q^(head+1)+Σ_properTail(q^(wait+1)−1))<B.
```

A nonresonant zero has at least three positive returns, so the proper tail is nonempty and the
left side is at least `q(2q−1)`. Lean therefore proves that every `2≤B≤2q²−q` is mortal exactly
when `B=q^(head+1)`. This strictly improves the raw additive floor `3q−2` and supplies a
multiplicative pruning law for the remaining finite candidates.

The common-geometric-base hypothesis cannot be weakened to total divisibility of an arbitrary
scale alphabet. Lean checks that `[3,15,3,3,15,3,3,3]` is pairwise totally ordered under
divisibility, yet its normalized bridge vanishes at the nonresonant root `d=25/27`. This is an
arbitrary-scale no-go, not a counterexample to ReturnSquare at one composite base.

Two further return architectures are checked. The exact parity-Collatz pencil
`C₀+(−1)ⁿC₁+n(−1)ⁿC₂` has one rank-compatible normal form under the stated singularity,
tangency, and positive-return hypotheses; its physical pair preserves a nonzero line modulo
seven and is immortal. In contrast, the two-scale modes `(1,p,q)` produce a minimal
three-state pencil with rail `pⁿ↦qⁿ`, an internal rank-one return, and a genuine nonresonant
two-return zero at `(p,q,c)=(3,6,−1/9)`.

The subsequent amalgamated guard closes the missing legal-wait invariant. Its three modes
`(1,p⁻¹,p^(s−1))` retain a rank-two physical cut and rank-one zero return. Lean checks the
total `ℙ¹(ℚ)` action, forward-invariant p-adic trap, exact wait and carry-depth forcing,
ready-tail coordinates, complete inverse cylinder grammar, and the full equivalence

```text
physical mortality ↔ positive-return orbit reaches 1 ↔ TransGen LegalStep ρ 1.
```

The exact return series still needs three states. Concrete checked examples include the
denominator-cleared identity `B²AB²=0` and a ready nonterminal fixed point.

Lean now factors the deterministic orbit further. In the coordinate `x=z/(z−1)`, a nonterminal
non-pole step is a variable-length p-adic prefix decoder followed by one fixed
fractional-linear formula. Readiness is exactly unit membership of the decoded prefix, and the
reciprocal residual on each branch updates affinely.

The reciprocal center displacement gives the sharper global coordinate

```text
w=(ρ−α)/(z−α),              z=α+(ρ−α)/w.
```

Reset is `w=1`; the terminal residual is `−(ρ−α)/(α−1)`. Lean proves that each positive wait is
one exact rational p-adic sphere, that the spheres are pairwise disjoint, and that the displayed
Möbius inverse branch is a bijection between its sphere and the rational unit shell. Transport
through this coordinate yields the complete equivalence

```text
physical mortality
  ↔ terminal residual has a nonempty positive inverse address from 1.
```

Distinct positive branches have no common finite fixed point. The corpus also checks an exact
rational period-three survivor with wait itinerary `1,2,3`; its first two legs are equal-depth
resonances and its third is nonresonant descent.

The resonance analysis is exact. If the unit tail differs from `α/(ρ−α)` at depth `n`, then
`n<a` forces the next ready wait to be `n`, while `n>a` destroys readiness and poisons every
subsequent positive step. The exact center has no ready continuation. Every infinite ready
chain therefore resonates at depth `a` arbitrarily far along the chain. After a resonant output
factors as `p^(a+h)U`, the correct nested readiness depth is

```text
vₚ(U−1)=(s−1)(a+h).
```

The reported expression `(s−1)a+sh` was too large by `h`.

Finally, reduced rational ready-tail rails with affine wait update are excluded. An infinite
set of defined samples forces a polynomial identity; reducedness then gives
`P(λXᵈ)∣Q(X)`. Degree, constant-coefficient, and leading-coefficient comparisons force
`d=1` and `α=λ^(s+deg P)`, contradicting the unit valuation of `α` whenever
`vₚ(λ)≠0`. The intermediate degree theorem excludes `d>1` for every nonzero `λ`.

Clearing rational parameters gives an exact primitive integer-pair recurrence. Its
projectivization is proved equal to the decoded residual step. A generic determinant lemma then
confines every common reduction factor, and the guard specialization proves

```text
gcd reduction coprime to p divides DL(pᵃ−1).
```

For every prime `ℓ∣pᵃ−1`, the reduced pair either satisfies `m′≡n′ (mod ℓ)` or `ℓ` divides the
common cancellation factor. This is an exact reset-or-cancellation dichotomy, not yet a finite
decision sieve.

The cyclotomic gate now retains multiplicity on the no-reset side. If every prime factor of
`Φₐ(p)` outside the exponent support misses reset, the product of its full prime powers divides
the common cancellation. A nonterminal step therefore obeys both a terminal-defect height bound
and the sharper content-weighted pressure law

```text
p^((s−1)a) Pₐ(p) ≤ (|A|+|D|+|L|)H.
```

This removes repeated primitive prime powers as an untyped loss. Above wait two, Lean also
reconstructs the strong-part growth interface

```text
Φₐ(p) ∣ aPₐ(p),
p^((s−1)a)(p−1)^φ(a) ≤ a(|A|+|D|+|L|)H.
```

The literature's exact `Φ⁎ₐ(p)` classification is no longer required for this bound.

The converse normalization seam is now closed. Lean proves that canonical rational
numerator-denominator pairs are primitive, that the target unit condition forces the entire
`p^(sa)` scale into the raw common factor, and hence that every decoded rational step lifts to
one `PrimitiveIntegralStep`. Exact decoded paths lift without changing their length. A safe
exact-order quotient invariant therefore proves physical immortality directly; the
drift-divisor subgroup-avoidance family is nonvacuous even when the chosen terminal
coefficients are not themselves primitive.

At critical depth two, Lean now splits complementary endpoint contents as

```text
h=ηu,    k=θv,    ηθ=DL,    uv=pᵃ−1,
u,v>0,      gcd(u,θ)=1.
```

The attached `2 × 2` decoder has determinant `−1` and factors exactly as

```text
[[v,q²],[1,(q+1)u]] = [[1,v],[0,1]][[0,1],[1,(q+1)u]].
```

Thus its moving factors are continued-fraction data. Its explicit inverse confines every
subsequent common divisor to fixed coefficient support. Every prescribed factor of `pᵃ−1`
not swallowed by `h` divides `k`, with multiplicity, and is coprime to the target denominator.
In the weighted norm `|x|+4|y|`, every branch with `v≥2` contracts by at most `3/4` after
the natural `p^(2a)` rescaling. The exceptional branch `v=1` is reduced to one exact
first-order maximal-cancellation recurrence.

Parity now closes that exceptional branch as an infinite escape. Lean first proves generically
that two adjacent rational p-adic units force the valuation prime to be odd, then applies this
to the guard parameters. If `R=A+D−L` is odd, every primitive endpoint numerator reachable
from reset is odd, while the canonical physical target has numerator zero. Thus physical
mortality is impossible. If `R` is even, a maximal depth-two step simplifies to

```text
r′=θt+(Dq²+A−L)t′.
```

Its target numerator is odd; if another step follows, the next Smith coordinate `v` is even.
Thus maximal steps cannot terminate or occur consecutively. The proof consumes the existing
decoded-to-primitive lift, cumulative step equation, and Smith split; no second execution
structure or quotient state was introduced. See
[`audits/m32-parity-maximal-isolation-2026-08-04.md`](audits/m32-parity-maximal-isolation-2026-08-04.md).

The motivating multi-wait cocycle did not survive reconstruction. One step is exact in a
lagged wait frame; changing to the next wait requires a separate rational gauge. Lean checks
the lagged transfer, frame change, and honest composed cocycle. The ungauged global path bound
is false and is not part of the corpus.

Consecutive primitive endpoint reductions now carry one exact primitive edge coordinate. With
`q=p^a`, `Q=p^b`, and `Xᵢ=(tᵢ,hᵢtᵢ₊₁)ᵀ`, prequotient coprimality and a new depth-uniform
transport theorem give

```text
Q^s hᵢ Xᵢ₊₁ = [[0,Q^s],[DL(q−1),A+Dq^s−LQ]]Xᵢ.
```

No complementary content or tangent state enters the matrix. One fixed integral basis also
conjugates every rational wait gauge to `diag(1,Q²/q²)`. These theorems remove the missing
carried-coordinate and wait-gauge shear obstructions, but do not prove cone entry, a local
continued-fraction selector, or global height descent. See
[`audits/m32-prequotient-adelic-2026-08-06.md`](audits/m32-prequotient-adelic-2026-08-06.md).

The later Jacobi handoff proposal also failed reconstruction. The exact denominator recurrence
retains the coefficient `A+Dqˢ−Lq′`. If a divisor of reverse content recurs in the next
cyclotomic boundary outside `L(A+D−L)`, Lean proves that it is coprime to the next forward
content and divides the next reverse content with full multiplicity. Thus recurring factors do
not alternate into forward cancellation. See
[`audits/m32-jacobi-handoff-2026-08-05.md`](audits/m32-jacobi-handoff-2026-08-05.md).

Depth two now also has a coefficient-level prime-adic wall. For an integral presentation
`center=A/L`, `drift=D/L`, put `R=A+D−L` and, at any prime `ℓ`,

```text
λL=vℓ(L),  λR=vℓ(R),  λD=vℓ(D),  e=vℓ(p−1),  ε=vℓ(2).
```

Lean proves that `R≠0`, `λR<λL+e`, and

```text
2λR < λD+e+min(λL,λR+ε)
```

make the open `ℓ`-adic reset ball invariant under every positive decoded branch. The endpoint
identity is checked directly in the existing coordinate; the zero numerator-blade branch is
handled separately and returns exactly to reset. Terminal lies outside the ball, so the
arbitrary-word compiler yields physical immortality. Consequently every prime divisor of
`p−1` divides `R` for a mortal guard. The theorem does not assert that an arbitrary
common-period tail enters the ball. See
[`audits/m32-universal-boundary-2026-08-05.md`](audits/m32-universal-boundary-2026-08-05.md).

The proposed exact-order continuation is now fenced on its other side. Lean checks the
even-reset-defect guard `p=3`, `A=R=249398`, `D=L=1`: wait four enters the strict `5`-adic reset
ball, wait one breaks the exact order and returns to its boundary, and the target remains ready
at wait one. The bridge's primitive reduction removes exactly `18`, coprime to `5`, while its
denominator grows from `19` to `270178`. This excludes every uniform first-bridge invariance,
auxiliary-content, repetition, or denominator-descent charge under continued readiness. The
submitted endpoint normalization formula was not duplicated: it is the existing complete
cancellation law transported through the checked endpoint factorization. See
[`audits/m32-order-breaking-bridge-2026-08-05.md`](audits/m32-order-breaking-bridge-2026-08-05.md).

The proposed all-legal block theorem is now false. Lean checks the fixed guard

```text
p=3,   A=17,   D=−5,   L=16,   reset=3/4,
```

whose reset is ready and fixed, together with legal off-reset corridors longer than any
prescribed bound. Every corridor edge has wait one, exact primitive content `−4`, and Smith
coordinate `v=2`. Both the carried prequotient pair and the actual primitive Smith quotient are
primitive and rise strictly along arbitrarily long runs of consecutive edge coordinates; the
raw Smith decoder output is exactly four times the latter pair. A new generic theorem verifies
that the primitive endpoint equation
is the actual rational `guardedStep`, so legality is not inferred from a parallel recurrence.
This rejects coefficient-uniform carried or Smith descent over all legal corridors. It does not
reject a theorem anchored at reset or the terminal boundary: every constructed state is off
reset, while reset itself is fixed. See
[`audits/m32-periodic-shadow-2026-08-06.md`](audits/m32-periodic-shadow-2026-08-06.md).

The proposed positive-renewal continuation is also closed. The existing exact branch-similarity
theorem already proves that every nonempty aligned macro subtracts its full schedule weight from
p-adic separation, so no fixed macro or finite aligned ray cycle can replenish shadow depth.
Formalization strengthens the fixed obstruction family in the other direction: exact remaining
depth two, together with fixed coefficients, wait, content, and Smith label, coexists with
arbitrarily large endpoint and carried heights. A new cumulative theorem records the
reset-history datum exposed by this attack exactly:

```text
Δ(P₀,adj(M_u)V)=p^(s∑u)Δ(Pᶜ_u,V).
```

The local renewal dichotomy is therefore exhausted. See
[`audits/m32-renewal-collapse-2026-08-07.md`](audits/m32-renewal-collapse-2026-08-07.md).

The next ratchet shows that the pulled-back family is not radially moving at the distinguished
prime. Every nonempty positive endpoint product reduces modulo `p` to one fixed rank-one flag,
and every actual cumulative prefix from reset has the exact full-weight kernel

```text
ker(M_u mod p^(s∑u)) = (ℤ/p^(s∑u)ℤ)·P₀.
```

Positive endpoint terminality is also complete: it is equivalent to inverse address one, so the
endpoint zero language is singleton-or-empty and physical mortality is exactly the existence of
a nonempty endpoint zero. The coefficients `(3,2,122753,−17,39232)` have unique terminal word
`[1,1,1]`, refuting every universal two-return bound. The live question is now a coefficient-
effective auxiliary-place bound on the global angular carry, opposed by an exact aperiodic
reset-started orbit with unbounded denominators. See
[`audits/m32-fixed-geodesic-endpoint-completeness-2026-08-07.md`](audits/m32-fixed-geodesic-endpoint-completeness-2026-08-07.md).

The fixed-support universality branch is now bounded without enlarging the Lean API. A finite
control system whose canonical tails are rational functions of fixed auxiliary-prime powers and
whose waits are affine in their exponents cannot execute a repeatable cycle. Laurent-monomial
charts cannot execute even one nonconstant instruction, and one affine monomial ray has at most
five exact instruction samples. The proof is an independently reconstructed combination of
paired-prime-power Zariski density, Laurent-support comparison, the checked common mod-`p` flag,
and the Gauss valuation. It is retained as audited `R32-O15`, not as a second polynomial-chart
library. See
[`audits/m32-fixed-support-toric-obstruction-2026-08-08.md`](audits/m32-fixed-support-toric-obstruction-2026-08-08.md).

The nonsplit cubic fallback has also lost its proposed punctuation channel. `CubicReturn` proves
that `A³=NI`, with `N≠0`, reduces every arbitrary return word exactly to a word over the three
residue returns and transfers physical mortality to that finite triple. The surrounding audits
derive a common-left reflection form for every irreducible cubic and the exact pure
one-singular normal form `(P R,P,P Jμ)`. Lean now checks the decisive synthesis: for row
`(1,1)` and column `Pe₁`, both exceptional reverse-compiler scalars are `μ⁻¹`. The pure fork is
therefore already GPI₂; only the non-pure recurrence-of-reflections orbit remains independently
open. See
[`audits/m32-cubic-punctuation-collapse-2026-08-08.md`](audits/m32-cubic-punctuation-collapse-2026-08-08.md)
and
[`audits/m32-cubic-reflection-generic-bridge-2026-08-09.md`](audits/m32-cubic-reflection-generic-bridge-2026-08-09.md).

The non-pure fork is now canonical without another Lean API. Projected multiplication on the
cubic field's trace-zero plane gives `Mₙ=F T_(γθⁿ)` with arbitrary twist `F`; Clifford
normalization turns mortality into endpoint reachability on the determinant null conic. The
explicit physical family with characteristic polynomial `X³−X−1` has two unit returns generating
a free binary submonoid with an injective rational-line orbit. This rejects finite bridge-state
or bounded-length collapse from recurrence order and involutivity alone. That first line witness
was not singular-endpoint-faithful; `R32-S42` below closes precisely that former seam. The
trace/Jordan coordinates were culled as a duplicate formal representation; see
[`audits/m32-cubic-null-conic-orbit-2026-08-10.md`](audits/m32-cubic-null-conic-orbit-2026-08-10.md).

The formerly missing endpoint placement is now realized, and formalization cuts deeper than the
submitted numerical instance. `CubicReturnNonPure` defines one common non-pure companion ambient,
proves its exact order-three return recurrence, invertibility, failure of every pure-cubic
relation, and rank two of two physical cuts. The first twist checks
`M₀M₁M₀=0`, while audited interval ping-pong keeps its selected semigroup free. For the
second twist Lean proves that every word over selected waits `{1,5}` misses the actual singular
kernel, yet the strictly unselected word `[12,12,8,12,12,15,8]` gives an exact zero between
singular returns. This closes endpoint geometry and kills selected ping-pong as an arbitrary-word
guard. The live cubic object is the complete fixed recurrence, not another reflection coordinate
system. See `R32-S42` and
[`audits/m32-cubic-endpoint-false-waits-2026-08-11.md`](audits/m32-cubic-endpoint-false-waits-2026-08-11.md).

The false-wait family's normalized lower-left coefficient is now identified exactly with the
integral recurrence `u₀=u₁=0`, `u₂=1`, `uₙ₊₃=uₙ−uₙ₊₂`. Lean proves a conserved cubic norm on
consecutive triples and reduces every triangular wait to the fixed Thue equation
`x³−xy²+y³=1` of discriminant `−23`. The zeros `0,1,5,14` are checked, so wait fourteen enlarges
the former safe alphabet. The Delone–Nagell classification and an audited exclusion of its fifth,
negative-index orbit point prove that these are all the natural zeros. See `R32-S43` and
[`audits/m32-cubic-defect-thue-2026-08-30.md`](audits/m32-cubic-defect-thue-2026-08-30.md).

The complete false-wait return is now one linear projection of the same recurrence window. Lean
checks its determinant and two ternary cancellations in which every factor and adjacent pair is
nontriangular. The recurrence-digit continuant also contains an exact four-ray projective cycle.
Entry, any number of cycles, and exit give the upper-triangular words
`[19,15][7,8,21,15]ᵏ[7,8,2]` of length `5+4k`. A uniform induction checks that every nonempty
proper suffix is nontriangular, so these words are concatenation-prime inside the triangular
language. This excludes bounded triangular-macro factorization, but proves neither nonregularity
nor decidability of the complete language. See `R32-O23`, `R32-O24`, and
[`audits/m32-unbounded-prime-continuants-2026-08-31.md`](audits/m32-unbounded-prime-continuants-2026-08-31.md).

The same fixed terminal language now contains a free binary radix stack. Wait five and the
nine-wait block `[8,1,15,8,1,8,15,21,15]` are projectively
`[[48,274],[0,300]]` and `[[48,149],[0,300]]`. Lean derives their complete base-`(4,25)`
positional product and proves injectivity modulo four, including under arbitrary projective
rescaling. Thus depth `n` contains `2^n` distinct terminal transformations. Every one prefixes
the checked endpoint bridge to another zero, and the resulting bridge transformations remain
projectively distinct. This kills finite exact-product stabilizer nuclei, but not a quotient
tracking only the common fixed terminal ray. See `R32-S57` and
[`audits/m32-cubic-continuant-radix-2026-08-31.md`](audits/m32-cubic-continuant-radix-2026-08-31.md).

`CubicContinuantReader` closes the corresponding write-only seam. Two explicitly repeated
positive terminal-loop words realize the normalized inverse matrices
`[[25/4,−274/48],[0,1]]` and `[[25/4,−149/48],[0,1]]`. Lean proves that each reader times its
matching radix generator is `25I`, and lifts this equality through the nonzero physical scales
to deletion of the head of every encoded word. The same module computes the mismatch defect:
the two wrong reader-letter pairs are opposite translations by `125/48` and multiply to the
identity projectively. Thus the readers are exact but not locally sound without another trap.
See `R32-S58` and
[`audits/m32-cubic-continuant-reader-2026-08-31.md`](audits/m32-cubic-continuant-reader-2026-08-31.md).

`CubicContinuantMismatchClock` repairs that cancellation in a designated physical comparison
word. Each reader-writer pair is followed by the same true radix writer, so successive signed
errors acquire weights `(4/25)ⁱ`. Lean proves injectivity of the cleared signed code on digits
`−1,0,1` by peeling its head modulo four. Repeating the true-reader exactly once per check then
removes the common clock baseline. A separately checked split of the known singular endpoint
bridge maps the residual upper translation to a nonzero scalar multiple of `M₀`. Consequently,
the complete physical endpoint word vanishes exactly when every guessed bit equals its written
bit, and every interior wait is positive. This is a sound comparator for that balanced spelling,
not an arbitrary-word compiler converse. See `R32-S59` and
[`audits/m32-cubic-continuant-mismatch-clock-2026-08-31.md`](audits/m32-cubic-continuant-mismatch-clock-2026-08-31.md).

`CubicContinuantSelfBalance` removes the exact-cleanup assumption. For `n` checks and an
arbitrary cleanup count `m`, Lean computes the remaining affine ratio and shift and reduces
endpoint vanishing to one rational balance equation. Every nonzero signed radix has even
`5`-adic and `2`-adic valuation. A deficient cleanup suffix gives the equation's other side odd
`5`-adic valuation; an excess suffix gives it odd `2`-adic valuation. Hence the endpoint bridge
self-enforces `m=n`, after which the signed-radix theorem forces every check to match. The final
physical theorem retains every nonzero projective scale and proves positivity of every interior
wait. It still assumes complete clocked check blocks, and the fixed family is already mortal by
an unconditional bridge, so an instance-dependent target and a raw-word control phase remain
necessary. See `R32-S60` and
[`audits/m32-cubic-continuant-self-balance-2026-08-31.md`](audits/m32-cubic-continuant-self-balance-2026-08-31.md).

`CubicContinuantPunctuation` completes the raw separator analysis. Lean factors every return
determinant through one integral quadratic coefficient, proves its lagged positive recurrence,
and derives positivity at every nonzero wait. Consequently, `M₀` is the unique nonunit return
and every positive-only word is invertible. An exact outer-product factorization of `M₀`, the
natural-number/optional-natural relabelling, and the generic rank-one fracture theorem then give
an iff between unrestricted mortality and one scalar bridge over positive waits. A second exact
seven-wait bridge zero is checked. This reduces the full fixed language to its positive scalar
bridge semantics, but the already-mortal fixed instance cannot itself carry an
instance-dependent undecidability reduction. See `R32-S61` and
[`audits/m32-cubic-continuant-punctuation-2026-08-31.md`](audits/m32-cubic-continuant-punctuation-2026-08-31.md).

`MatrixSemigroup` and `CubicContinuantNeutrality` record the corresponding syntax no-go. Lean
proves generically that inserting a word with product `λI`, `λ≠0`, multiplies every contextual
product by `λ` and therefore preserves zero exactly. The cubic specialization applies this to
each correct physical reader-writer pair. No homogeneous context in the same `2×2`
representation can enforce the presence, count, or boundary of those neutral blocks. The result
does not exclude quotient-saturated source grammars or an independent phase/control component.
The cubic module also constructs a malformed positive carry word:
`(R₀G₁)⁴G₁(R₁G₀)²⁵R₁∼I`. Lean proves the normalized `25³⁰I` identity, lifts it through all
nonzero physical scales, proves its length `38,742` and positivity, and derives contextual
insertion invariance. Thus the clocked affine component cannot itself enforce one bounded error
digit per level.
See `R32-O26` and
[`audits/m32-projective-neutral-insertion-2026-08-31.md`](audits/m32-projective-neutral-insertion-2026-08-31.md).

The punctuation module also records the first exact quotient structure of the remaining positive
bridge language. Three one-letter prefixes act as scalar identities on the terminal row, and two
multi-letter prefixes have exact shorter row aliases. Lean packages the eight hits returned by a
bounded length-eight census, proves that every one reduces projectively to one of the two
length-seven bridge cores, and derives all eight full zeros from those core incidences. The
bounded census is computational evidence; the row identities and indexed reductions are kernel
checked. See `R32-S62` and
[`audits/m32-cubic-bridge-aliases-2026-08-31.md`](audits/m32-cubic-bridge-aliases-2026-08-31.md).

The two-core closure fails one level later. `CubicContinuantPunctuation` now indexes eight new
length-nine bridge words and proves each separator incidence and full bridge product zero. Three
additional exact terminal-row aliases explain the derived part of the same bounded census. The
facts that the census has `35` hits, that `27` reduce, and that the eight displayed words survive
all checked shorter aliases are computational; the eight zeros and three aliases are formal.
This redirects the decision lane toward the much less collisional separator-column geometry,
and away from symmetric row/column normal forms. Global column
injectivity is already false: the two length-seven cores collide projectively on the accepting
ray, and every correct read-write block supplies a later neutral collision. See `R32-S63` and
[`audits/m32-cubic-length-nine-bridges-2026-08-31.md`](audits/m32-cubic-length-nine-bridges-2026-08-31.md).

`CubicContinuantEndpoint` now puts the scalar bridge in its exact endpoint chart. The basis
`[[-79,1],[-90,0]]` sends the separator source to `e₀` and its covector to `−90e₀ᵀ`; for every
word, the conjugated product has the same determinant and the bridge scalar is `−90` times its
upper-left entry. Since every positive product is a unit, mortality of the fixed family is
equivalent to a positive endpoint word sending `e₀` to a nonzero multiple of `e₁`. Lean also
checks the distinct equal-length-seven accepting collision explicitly. Thus raw source freeness
is impossible; the live geometric target is classification of source-ray stabilizers and
accepting-ray arrivals, without assuming unique decoding. See `R32-S64` and
[`audits/m32-cubic-endpoint-chart-2026-09-01.md`](audits/m32-cubic-endpoint-chart-2026-09-01.md).

`CubicContinuantInternalPump` then finds exact internal stabilizers, not just accepting-fibre
collisions. Two non-scalar length-three loops preserve the rays `(4,3)` and `(1,4)` with scales
`7776000` and `−32348160`. Inserting either loop `k` times into its length-seven bridge core gives
an injective family of positive words of length `7+3k`, with explicit nonzero accepting scale and
full zero product for every `k`. More sharply, the shorter suffix and its one-loop extension are
distinct projectively equal source words, and Lean checks every source-reading suffix of the
longer word remains nonaccepting. Thus unique first-hit decoding already fails away from the
accepting fibre, and quotienting only scalar-identity words is insufficient. See `R32-S65` and
[`audits/m32-cubic-internal-pumps-2026-09-01.md`](audits/m32-cubic-internal-pumps-2026-09-01.md).

`CubicContinuantBinaryPump` upgrades the unary obstruction to a binary first-hit language. The
two positive length-four blocks `[1,15,7,1]` and `[1,15,38,6]` are non-scalar and safely fix the
same nonaccepting ray `(4,3)`, with distinct nonzero scales. Their literal concatenation code is
injective. For every bit string `β`, Lean proves that `[13] ++ code(β) ++ S` is a positive bridge
of length `7+4|β|`, its full product vanishes between singular returns, and every proper suffix
remains nonaccepting. Fixed width `n` therefore gives exactly `2^n` distinct equal-length
first-hit bridges, all projectively colliding at acceptance. This is literal bridge-language
freeness; freeness of the loop matrices themselves is not part of `R32-S66`. See
[`audits/m32-cubic-binary-pumps-2026-09-01.md`](audits/m32-cubic-binary-pumps-2026-09-01.md).

`CubicContinuantTransversePump` proves that the hidden binary stack is algebraically genuine.
In the common-ray basis `[[4,1],[3,1]]`, the two physical loop products become nonzero scales
times upper-triangular affine maps. Their contractions preserve `[0,1]`, their digit chambers are
disjoint, and the resulting affine address is injective. Lean lifts this to projective
injectivity of arbitrary full physical loop products: distinct bit strings never give scalar
multiples of the same matrix. Yet a generic ray-stabilizer theorem proves that after a right
context reaches the stabilized ray, inserting any such word only multiplies every left-context
incidence by its nonzero eigenvalue. The entire free projective stack is therefore invisible to
zero observation after the fixed suffix. See `R32-S67` and
[`audits/m32-cubic-transverse-pump-2026-09-01.md`](audits/m32-cubic-transverse-pump-2026-09-01.md).

`CubicContinuantSourceDecoder` proves that the same pump is completely readable before the
ray-reaching suffix. The original separator source is `(11,−123)` in the common-ray chart. Lean
derives its rational projective coordinate, uses a period-49 modulo-197 orbit certificate to
recover the number of true letters, and uses an exact real shell narrower than one factor of
`625` to recover the number of false letters. The affine address then recovers the full bit
string. Exact conjugacy lifts this to projective injectivity of the physical pump action on the
original source. See `R32-S68` and
[`audits/m32-cubic-source-decoder-2026-09-01.md`](audits/m32-cubic-source-decoder-2026-09-01.md).

`CubicContinuantRayTransport` proves an exact connector from arbitrary upper-triangular terminal
loops to the common-ray chart. Instantiating it with the positive and negative translation
blocks from `CubicContinuantReader` gives two strictly positive physical words whose normalized
affine digits have opposite signs and the common contraction ratio `9/340`. Lean also checks a
six-wait expanding common-ray loop with ratio `1125/1088`, then proves that its three terminal
suffixes already reach the accepting ray. Signed affine synthesis is therefore available, but
the first expanding candidate is not a lawful first-hit pump. See `R32-S69` and
[`audits/m32-cubic-ray-transport-2026-09-01.md`](audits/m32-cubic-ray-transport-2026-09-01.md).

`CubicContinuantSingletonSelector` closes the existential left-annihilator seam. A four-wait
prefix and exact nonnegative repetitions of the two terminal translations from
`CubicContinuantReader` produce a positive physical word of length `9,531,594`. Its normalized
row is `[1,s(00)]`. A generic Lean theorem proves that `[1,s(β)]` annihilates a normalized source
image exactly when its address is `β`; exact basis pairing and nonzero projective scales then
give the physical biconditional `rΠ(L ++ E(γ))c=0 ↔ γ=00`. This is a fixed encoded-language
selector, not an arbitrary-word converse or a complete compiler. See `R32-S70` and
[`audits/m32-cubic-singleton-selector-2026-09-01.md`](audits/m32-cubic-singleton-selector-2026-09-01.md).

`CubicContinuantSelectedComparator` composes the balanced signed-defect clock with the singleton
selector. Lean proves that the resulting positive physical incidence against `E(00)c` vanishes
exactly when every guessed bit equals its writer. The same module proves the sharp syntax
fracture: two opposite unclocked wrong reads form a positive length-`3265` nonzero scalar
identity, so insertion into the singularly punctuated singleton zero yields a distinct malformed
zero. The local comparator is complete, but every global converse must quotient projective
identities as epsilon stutters or make them observable outside the homogeneous return quotient.
See `R32-S71` and
[`audits/m32-cubic-selected-comparator-2026-09-01.md`](audits/m32-cubic-selected-comparator-2026-09-01.md).

`CubicContinuantSourceStabilizer` proves that scalar identities do not exhaust the selected
source fibre. One explicit positive length-`29,004` word realizes the non-scalar affine map
`[[4/25,553/750],[0,1]]`, which fixes the original separator source exactly. Appending it to the
selected `00` encoding preserves the source ray by a nonzero scale but changes the projective
matrix product. Lean checks the exact translation relation, realization, source fixation,
nonscalarity, positivity, lengths, ray collision, and unit-cancellation separation. See
`R32-S72` and
[`audits/m32-cubic-source-stabilizer-2026-09-01.md`](audits/m32-cubic-source-stabilizer-2026-09-01.md).

`CubicContinuantMacroNormalForm` gives a complete effective projective quotient for words already
segmented over the two cubic radix writers and their two positive readers. Lean evaluates each
word to an integer height and rational shift, proves the exact affine product formula, and proves
that equality of these fields is equivalent to projective equality of both normalized and
physical products. It also checks the neutral-kernel biconditional, exact inverse words, quotient
identity, positivity, and the `R32-S71` mismatch witness. The theorem excludes the independent
terminal translations, transverse pumps, and unsegmented raw waits. See `R32-S73` and
[`audits/m32-cubic-macro-normal-form-2026-09-01.md`](audits/m32-cubic-macro-normal-form-2026-09-01.md).

`CubicContinuantSelectedCleanup` strengthens the selected comparator to an arbitrary number of
true-reader cleanup blocks. A uniform bound on the signed mismatch radix and the exact selector
row offset exclude every cleanup count except the number of clocked checks. Lean proves the full
physical biconditional: selected incidence vanishes exactly when cleanup equals check count and
every guessed bit matches. The module also checks the terminal affine form, connector, selected
row, positivity, incidence factorization, and exact reduction to `R32-S71` at balanced cleanup.
See `R32-S74` and
[`audits/m32-cubic-selected-cleanup-2026-09-01.md`](audits/m32-cubic-selected-cleanup-2026-09-01.md).

`CubicContinuantTranslationLattice` packages arbitrary nonnegative counts of the four positive
terminal translations with exact shift, physical realization, positivity, and length.
`CubicContinuantFreeSourceStabilizer` instantiates this lattice at shift `-41/90`, which sends the
safe transverse ray back to the separator source. Lean proves that sandwiching every transverse
binary address produces a positive, projectively injective source-stabilizer family. After the
selected `00` prefix, width `n` supplies exactly `2^n` equal-length, pairwise projectively distinct
products in one observed source fibre. See `R32-S75` and
[`audits/m32-cubic-free-source-stabilizer-2026-09-01.md`](audits/m32-cubic-free-source-stabilizer-2026-09-01.md).

`CubicContinuantFreeSourceProbe` proves that this free memory remains readable after storage.
Appending one positive wait after the safe suffix exposes the exact common-ray coordinate
`-26658067/399826944`. A modulo-`197` unit certificate recovers the number of one-bits from its
valuation; a positive shell narrower than the false-letter factor `625` recovers the number of
zero-bits; affine-address injectivity then recovers their order. Lean transports the decoder back
to the physical positive words and proves projective source injectivity for words of length
`71,192+4|β|`. See `R32-S76` and
[`audits/m32-cubic-free-source-probe-2026-09-01.md`](audits/m32-cubic-free-source-probe-2026-09-01.md).

`CubicContinuantTerminalRayNoGo` closes the obvious pop-reader route through the fixed ray
connector. It defines the full segmented grammar of radix writers, positive readers, and all four
terminal translations, proves that every product has diagonal ratio `(25/4)^h`, and computes the
transported transverse ratio as `(9/340)(25/4)^h`. Its `17`-adic valuation is always `-1`, whereas
both transverse inverse ratios have valuation zero. Lean proves the resulting direct
projective-inverse exclusion. The theorem is connector-specific, not a ban on alternative heads
or tails. See `R32-S77` and
[`audits/m32-cubic-terminal-ray-no-go-2026-09-01.md`](audits/m32-cubic-terminal-ray-no-go-2026-09-01.md).

`CubicContinuantReadableSourceSelector` bypasses that inverse wall with a positive height-five
gate. Exact terminal translations around `G₀⁵`, preceded by one translated row prefix, produce
the annihilator of the one-wait source coordinate at address `00`. Coordinate injectivity gives a
physical singleton biconditional over all binary addresses. A separate positive `T(41/90)` word
cancels the fixed source-return prefix, extending the gate to the complete readable-memory words.
Lean also proves positivity, exact length `535,731,813+4|β|`, and the marker corollary that the gate
on `00++payload` vanishes exactly for an empty payload. See `R32-S78` and
[`audits/m32-cubic-readable-source-selector-2026-09-01.md`](audits/m32-cubic-readable-source-selector-2026-09-01.md).

`CubicReadableMonotoneComparator` removes cancellation from the composed source-memory check.
Positive correction words make each matching reader-writer block projectively `T(0)` and each
mismatch projectively `T(1)`, so a schedule realizes translation by its ordinary mismatch count.
The `00` marker's source-coordinate gap and the resulting `(15/68)` mismatch row shift are both
nonnegative and vanish independently. Lean proves the full positive physical biconditional:
the gate vanishes exactly for an empty payload and a schedule in which every guessed bit equals
its written bit. The module also proves exact local costs, total length, positivity, transport,
and the normalized incidence formula. See `R32-S79` and
[`audits/m32-cubic-readable-monotone-comparator-2026-09-01.md`](audits/m32-cubic-readable-monotone-comparator-2026-09-01.md).

`CubicFalsePumpInverseConnector` shows that the fixed-connector valuation obstruction is not
global. Two alternative positive bridges and one certified terminal translation realize
`[[1,-1712/9],[0,625]]`, the exact two-sided inverse of the false transverse pump. Lean proves
that the literal positive word has length `37681`, that its concatenation with the physical
false pump is a nonzero scalar identity, and that this cancellation preserves every subsequent
suffix. It also isolates the operational defect exactly: every proper suffix of the right bridge
is nonaccepting, but the complete bridge reaches the accepting ray. See `R32-S80` and
[`audits/m32-cubic-false-pump-inverse-2026-09-01.md`](audits/m32-cubic-false-pump-inverse-2026-09-01.md).

`CubicTruePumpInverseConnector` completes algebraic reversibility of the transverse binary
alphabet. An exact two-translation terminal program around seven false radix readers, transported
by an alternative connector and preceded by three false inverses and `187` parabolic tuners,
realizes `[[1,-857689/1773],[0,336000/197]]`. Lean verifies that this is the two-sided inverse of
the true pump and that the literal positive word of length `306510` cancels it to nonzero scalar
identity while preserving every later suffix. The same module proves a generic operational
obstruction: any connector tail that lands the common ray on terminal `e₀` is itself an accepting
suffix, so the complete architecture cannot be first-hit safe without an additional masking
context or a different eigenline. See `R32-S81` and
[`audits/m32-cubic-true-pump-inverse-2026-09-01.md`](audits/m32-cubic-true-pump-inverse-2026-09-01.md).

`CubicBinaryPumpExactComparator` turns the two positive inverse words into an arbitrary-depth
whole-word comparator. It reverses the guessed bits, concatenates their inverse spellings, and
then appends the forward writer encoding. Lean proves both normalized cancellation orders and
uses projective freeness to show that the normalized product is projectively identity exactly
when the guessed and written lists agree. The theorem is transported to the literal physical
word, and arbitrary positive prefixes and suffixes are proved unable to weaken its contextual
converse. Positivity and the exact variable-rate length are also checked. This is a phased-language
equality test; first-hit safety and raw phase enforcement remain separate. See `R32-S82` and
[`audits/m32-cubic-binary-pump-comparator-2026-09-01.md`](audits/m32-cubic-binary-pump-comparator-2026-09-01.md).
The rank-(2,2) graph is no longer an independent residue. `RankTwoPunctuation` proves that every
compatible square with one rank-one loop and three units transports exactly to the existing raw
reverse compiler [`R32-M01`](SALVAGE.md#r32-m01-generic-reverse-edge-compiler). Its intrinsic
first scalar is the loop self-bridge and compatibility forces the second scalar to one; mortality
is exactly immediate loop nilpotence or one generic PI₂ instance. The remaining edge-rank
patterns and the effective cyclic-orbit discharge of the cross-edge case are audited as
`R32-S32`, using the locally recorded Evertse–Győry unit-equation
theorem. The full audited rank-(2,2) boundary is `Mort₃^(2,2) ≡ₘ GPI₂`; `R32-S35` separately
reduces arbitrary PI₂ to at most two GPI₂ queries. See
[`audits/m32-rank-two-punctuation-2026-08-08.md`](audits/m32-rank-two-punctuation-2026-08-08.md).

The proposed endpoint-only angular compactness has a checked counterexample. For the lawful
first-hit terminal word `[3,1]` at `(p,s,A,D,L)=(3,2,467,−35,124)`, Lean computes the full
endpoint product and primitive pole `(494,−41)` and proves that its emergent primes `19,41`
divide neither the coefficient/reset support nor any branch-cyclotomic factor. The surrounding
audit shows why: terminality leaves the angular extension lift free, and the pure-`p` wait gauge
has projective adelic height `p^(2|b−a|)` rather than one. `R32-O17` therefore retires every
support-only or direction-free product-formula proof. The exact additive continuant was already
present in the cumulative endpoint recurrence, so formalization adds only the consuming
counterexample. See
[`audits/m32-angular-emergent-primes-2026-08-08.md`](audits/m32-angular-emergent-primes-2026-08-08.md).

The recurrence-sensitive gcd has now been localized. The lower row of the final endpoint
transfer gives an exact Casoratian showing that every common divisor of the terminal scalar and
the angular coefficient divides the determinant of the preceding word. The final branch creates
no primitive normalization. The surrounding `R32-S33` audit combines this checked identity with
the existing recurrent-boundary and primitive-part theorems: exact-order mass persisting to the
right is forced forward, mass persisting to the left is forced reverse, the global wait gcd is
effectively finite, and divisibility-chain terminal schedules are decidable. The unformalized
global induction introduces no new state or recurrence API. See
[`audits/m32-casoratian-order-allocation-2026-08-09.md`](audits/m32-casoratian-order-allocation-2026-08-09.md).

The moving-support allocation is also exact. Outside `pDL`, an arbitrary composite divisor
enters forward content if and only if it divides both the current endpoint numerator and the
current branch boundary `pᵃ−1`. This theorem retains every prime-power multiplicity and gives the
Casoratian's emergent-prime consequence an exact activation rule. The report's reciprocal
coordinates and Wronskian were culled as duplicate representations; its no-Mahler theorem is
already subsumed by the checked rational-rail degree obstruction. See `R32-S34` and
[`audits/m32-moving-prime-ledger-2026-08-09.md`](audits/m32-moving-prime-ledger-2026-08-09.md).

The content calculus also subsumes the proposed endpoint potential without another Lean API.
Iteration in its fixed endpoint-adapted norm bounds cumulative content jointly with reduced
denominator, forces fresh activated primes to have count `O(N/log N)`, makes every activated
packet microscopic on an aperiodic orbit, and imposes logarithmic recovery after large
allocation. Consecutive full-numerator handoffs have bounded second wait. Formalization then
continued the reported order-breaking tuple instead of leaving it as an unproved candidate:
Lean checks its forced wait prefix `[4,1,1,1,1]` and the ensuing nonterminal 3-adic unit, which
lies in the forward-invariant trap. See `R32-S29`,
`ReturnGuard.Examples.orderBreaker_candidate_enters_trap`, and
[`audits/m32-sparse-genealogy-budget-2026-08-10.md`](audits/m32-sparse-genealogy-budget-2026-08-10.md).

The proposed all-packet endpoint potential is false. The period-three guard has exact primitive
forward and reverse contents, and its endpoint macro has two rational eigenlines. Lean proves
that every repeated legal period fixes the residual reset while the transverse eigenvalue gains
one exact factor of thirteen and the reset eigenvalue remains coprime to thirteen. This is
`R32-O20`, formalized by `ReturnGuard.Examples.cycle_endpointReductions` and
`cycle_transverseReservoir`; the associated reset-defect and terminal-content estimates are
audited corollaries of the existing `R32-S29` calculus rather than a duplicate API. See
[`audits/m32-transverse-reverse-reservoir-2026-08-10.md`](audits/m32-transverse-reverse-reservoir-2026-08-10.md).

First-hit terminality now has a sharper replacement for that false endpoint potential. Pulling
reset backward through the terminal address gives a canonical same-address companion, and the
existing inverse-address, primitive-lift, exterior-product, and complementary-content theorems
already own its exact transport law. Their audited synthesis turns actual reverse content into
companion forward content and compresses the unresolved mass to one angular gcd deficit. No
duplicate companion API was added. Lean instead checks the consuming counterexample:
`ReturnGuard.Examples.resetCompanion_counterfamily` is an unbounded family of one-return
first-hit histories for which the actual forward product exceeds the companion reverse product
by `(12n+1)/2`. Thus per-step shadow descent and multiplication of local Smith savings are false;
terminal-only bilateral amortization is pointwise vacuous and a coefficient algorithm for useful
constants is equivalent to guard decision by the singleton-or-empty endpoint language. Any
genuine successor must prove an explicit coefficient estimate on a broader nonterminal class.
See `R32-S39` and
[`audits/m32-reset-companion-2026-08-11.md`](audits/m32-reset-companion-2026-08-11.md).

The widened finite-atlas counter route is also closed without adding Lean code. For finitely
many rational tail charts and finitely many fixed additive wait shifts, polynomial divisibility,
degree at infinity, and leading/constant coefficient comparison force every control-cycle shift
to sum to zero. Recurrent shifts are therefore a coboundary; waits become bounded and the
deterministic rational orbit is eventually periodic. This is retained as audited `R32-O18`.
The existing formal one-chart rail and bounded-denominator periodicity theorem already own both
ends of the argument, while a general rational-function atlas would not tighten the surviving
history-sensitive enemy. See
[`audits/m32-finite-radial-atlas-2026-08-08.md`](audits/m32-finite-radial-atlas-2026-08-08.md).

The schedule-first counter route now has one exact Jacobi coordinate. Lean proves the consecutive
shell transition and the backward map's reciprocal difference factor. Their p-adic iteration
gives one compatible unit tail for every prescribed wait schedule; reset-started rational
realization is one scalar continued-fraction incidence. The audited consequences exclude finite
handoff alphabets and one fixed rational ready-tail chart from every aperiodic orbit. These
infinite completion and height arguments are not kernel checked; they consume the checked finite
identities and the existing formal rail theorem. See `R32-S38` and
[`audits/m32-jacobi-schedule-incidence-2026-08-11.md`](audits/m32-jacobi-schedule-incidence-2026-08-11.md).

These are structural and decidable-stratum theorems, not an `M₃(2)` resolution. The imported
order-four Skolem theorem used to classify rank-one profiles is not reimplemented in Lean. The
reverse compiler still assumes `αβ≠0`, but arbitrary PI₂ now reduces to at most two generic
queries. No universality or decision theorem is known for normalized GPI₂, despite its exact
shortcut-Collatz subfamily, or for rational inverse-address membership and its cyclotomic
cancellation histories. Their boundary is recorded in
[`audits/m32-rank-return-2026-07-28.md`](audits/m32-rank-return-2026-07-28.md) and scheduled in
[#11](https://github.com/forever-and-ever/math/issues/11) and
[#12](https://github.com/forever-and-ever/math/issues/12).

## Audited But Unformalized

[`G3-S01`](SALVAGE.md#g3-s01-shift-equivariant-zero-incidence) identifies same-zero dimension
with shift-equivariant row-column incidence dimension. Its static factorization is elementary;
the decisive burden is compatibility with common letter maps, which is why the support-only
rank arguments below do not settle the three-state wall.

The static half of [`G3-O05`](SALVAGE.md#g3-o05-cancellative-projective-state-tax) is fully
formalized: phase-aware prefix decomposition, free-group residual equality, one global rational
conic factorization of the paired zero support, and the rank-three bound for every finite sample.
Lean also checks the four role fractions and the rational odd-dimensional commutator law. The
remaining dimension-tax proof comprises the parameterized Stallings fiber product,
inverse-saturated projective descent, fixed-locus lemma, and the commutant classification excluding
`F₂×F₂≤PGL₃(ℚ)`. These are audited in
[`m34-cancellative-projective-no-go-2026-08-06.md`](audits/m34-cancellative-projective-no-go-2026-08-06.md).
No claim about general positive-only projective dynamics is made.

[`G3-O11`](SALVAGE.md#g3-o11-positive-shifts-do-not-force-saturation) closes that omitted
implication by counterexample. Lean checks three explicit integral generators on the whole free
monoid: their scalar zero language is `{t}`, every generator has rank two, selected reachable and
observable context matrices have determinants `1` and `−1`, and no matrix product vanishes. It
also checks the decisive collision `H_bγ=H_bH_tγ` with `γ≠H_tγ`, hence failure of backward
cancellativity. The injective semidirect-product labeling into a group containing `F₂×F₂`, the
infinite Fibonacci orbit, and the no-nilpotent-product strengthening remain audited paper
arguments; the formal counterexample does not depend on them.

[`G3-O17`](SALVAGE.md#g3-o17-paired-inverse-chamber) closes the paired-specific saturation
repair itself. Lean proves that every actual suffix residual has reduced sign form `+*−*`, every
phase-aware prefix residual has form `−*+*`, and the formal inverse states
`x⁻ᵝzxᵝz⁻¹` and `xz⁻²x⁻¹z²` have both sign turns. It checks their exact origin in the independent
role discrepancies, every Neary upper/lower endpoint letter, free reduction of all positive
continuations, and disjointness of both complete forward cones from every actual residual. Thus
inverse-orbit cofinality is false for the grammar; only an extra representation-specific
projective completion remains outside the theorem.

[`G3-O12`](SALVAGE.md#g3-o12-positive-reset-dimension-tax) attacks the constructive side without
formal inverses. Lean defines projective ray equality over an arbitrary finite-dimensional
rational vector space and proves that a legal prepend cylinder spanning the space forces its data
map to be injective. Applying this to both data letters at the single legal queue `qb` proves
`v_q∼v_ε` from the four reverse rule/erase equations. It also checks the determinant
`B²(B−1)(d_b−d_c)` for the standard homogeneous radix cylinder. The resulting four-dimensional
ambient tax for a faithful three-vector legal chart is retained as an audited dimension
corollary; the kernel theorem states the exact collision and hypotheses.

[`G3-S02`](SALVAGE.md#g3-s02-rank-two-kernel-bifurcation) records the singular geometry left by
that tax. Lean proves that a route difference in a common data kernel remains there through any
number of kernel-preserving toggles and is annihilated by the first subsequent data action. For
transverse coordinate kernels it also proves the exact projective fibre intersection: quotient
targets `[u:v]` and `[r:s]`, with `s≠0`, determine the bilinear ray `[rv:us:vs]`. These are
structure theorems, not a universal exclusion of common-kernel history-sensitive compilers or a
construction of the missing shift-equivariant bilinear invariant. The existing periodic compiler
now supplies the sharp countercase: Lean computes its exact common data kernel, proves that its
toggle leaves that kernel, and proves nonzero recovery by either next data action. Hence only the
toggle-invariant common-kernel subcase factors away.

[`G3-S04`](SALVAGE.md#g3-s04-symmetric-square-collision-and-fork-obstruction) is fully
formalized in `SymmetricSquareCollision`. Over an arbitrary commutative ring, Lean checks the
covariant Sym² matrix, its multiplication law, Veronese equivariance, determinant cube, tangent
determinant-square identity, and simultaneous-action scaling. Over `ℤ`, it proves exact zero iff
cross-determinant collision and the discrete nonzero lower bound `1`. It also proves

```text
det[ν(u) ν(v) ν(w)] = Δ(u,v)Δ(u,w)Δ(v,w),
```

and the resulting two-ray theorem for a singular Veronese carrier. For a nonsingular binary
matrix the checked symmetric square has rank exactly three. Composed with the independently
formalized carrier bound `G3-S03`, this excludes a direct non-elementary Sym² realization of the
complete `bcbc` fork. No declaration claims a syntax guard, directional pruning, positive
compiler, or minimality among arbitrary collision detectors.

[`G3-S05`](SALVAGE.md#g3-s05-fixed-full-rank-symmetric-square-leakage-no-go) is checked in the
same module. `leakedVeroneseColumns_det` gives the determinant of an arbitrary fixed three-state
leakage between two binary Sym² coordinate changes over a commutative ring. Its domain-valued
nonzero and contrapositive forms prove
that three pairwise distinct rays can land in a planar carrier only when the leakage determinant
vanishes. The G3-S03 application is conditional on exactly its carrier and three-distinct-ray
hypotheses; no theorem excludes singular, word-dependent, or source-dependent leakage.

[`G3-S07`](SALVAGE.md#g3-s07-fixed-rank-two-symmetric-square-leakage-is-elementary) is
formalized in `SymmetricSquareLeakage`. Lean proves that a rational rank-two `3×3` leakage has a
witnessed one-dimensional kernel, that agreement of leakage dynamics on three pairwise-distinct
Veronese rays forces a global intertwiner, and that the kernel is consequently a common Sym²
eigenline. It then checks the exact tensor bifurcation. A nonzero degenerate rational symmetric
tensor factors as a nonzero scalar times `ν(r)` and gives a common rational fixed ray. A
nondegenerate tensor gives a traceless twist `T` with `T²=δI`, `δ≠0`; determinant comparison
forces every invertible generator to commute or anticommute with `T`. Separate generic transport
lemmas verify that commuting preserves a twist eigenspace and anticommuting exchanges the
opposite eigenspaces. The top theorem assumes one fixed leakage, one quotient action per
generator, and three distinct source rays. It makes no claim about rank at most one,
word-dependent leakage, nonspanning orbits, syntax guards, or a mortality converse. The adjacent
`G3-S09` theorem closes rank at most one for a global fixed intertwiner.

[`G3-S09`](SALVAGE.md#g3-s09-fixed-symmetric-square-leakage-taxonomy) is checked in
`SymmetricSquareLeakageTaxonomy`. For a rank-one fixed intertwiner, Lean transposes the leakage,
extracts a witnessed generator of its one-dimensional range, and proves that generator is a
common dual Sym² eigenvector. The corresponding rational quadratic matrix transforms by
`AᵀQA=λQ`. Its degenerate case is formally factored as a squared rational linear form and yields
a common perpendicular ray. Its nondegenerate case supplies a traceless twist squaring to a
nonzero scalar; determinant comparison yields commutation or anticommutation with every
invertible generator. Lean also proves that rank zero means the matrix is zero and that
determinant-zero `3×3` matrices have rank at most two. The singular-intertwiner theorem then
combines rank zero, rank one, and `G3-S07` into `L=0` or elementary dynamics. The final corollary
derives both singularity and global intertwining from a dependent image of three pairwise-distinct
Veronese rays with pointwise quotient equations. An explicit nonzero middle-coordinate projector
agrees with zero on two distinct Veronese axes, proving that two-ray pointwise data cannot replace
the spanning hypothesis. No theorem promotes the `G3-S03` carrier to three underlying binary
rays or excludes word/source-dependent leakage.

The semantic core of [`G3-O04`](SALVAGE.md#g3-o04-expanding-affine-history-no-go) is formalized:
the reset-affine orbit, finite reverse box, exact caged DFA, regularity, and universal
noncomputability contradiction are kernel-checked. The remaining mechanization seam is uniform
extraction of a mathlib `ComputablePred` decision procedure from an encoded rational
normalization certificate. The finite graph algorithm is audited in
[`m34-expanding-history-no-go-2026-08-06.md`](audits/m34-expanding-history-no-go-2026-08-06.md);
the broader phrase “finitely many rational curves” is rejected without the formalized shared
affine-coordinate transition law.

For [`G3-C02`](SALVAGE.md#g3-c02-fixed-bcbc-singular-recognizer), Lean checks the complete
residual grammar, terminal grammar, affine state recurrence, determinants, canonical decoder, and
all intended terminal zeros. The remaining theorem is the arbitrary-control converse for the
displayed matrices. Its finite reverse graph is audited, but the rank certificate has not yet
been transcribed into Lean. No publication-facing theorem identifies the matrix and paired zero
sets until that transcription is complete.

For [`G3-C05`](SALVAGE.md#g3-c05-equal-length-mixed-branching-recognizer), no converse remains
outside Lean. The body `bcbcbb` has exact terminal grammar `P₀(A₀|B₀)*`, with two distinct
equal-length null blocks. Lean proves the grammar from residual paths, the complete raw-control
toggle normal form, the integral affine recurrence, and every node and dead branch of the
inverse congruence graph. The publication-facing theorem
`MixedBranchingRecognizer.recognizerCoefficient_eq_zero_iff_paired` identifies the displayed
three-state coefficient zero set with the paired coefficient zero set on every control word.
The same module checks singular data determinants, the exact common kernel, toggle involution,
nonzero boundary vectors, affine-chart suffix states, and absence of zero generator products.
This is a fixed-body countermodel only; no source-uniform terminal-section theorem is claimed.

For [`G3-M02`](SALVAGE.md#g3-m02-square-root-punctuation-fracture), the complete fracture,
explicit square identity, exact rank, and exact/weighted-series rigidity are formalized. The
source-specific reverse-marker exclusion and the immortality of every boundary-aligned additive
fusion are retained as audited paper proofs. [`G3-O10`](SALVAGE.md#g3-o10-square-root-boundary-saturation)
now closes the construction itself: Lean proves that every nondegenerate rank-one square root
scales both boundary vectors, hence preserves coefficient vanishing under either boundary
insertion. It also proves that every arbitrary Neary terminal match starts with `R_c`, that an
`R_b` prefix never vanishes, and the resulting same-zero contradiction on a square-free witness
pair. The final assembly of that pair from a complete width-at-least-three stroke history remains
an audited list-syntax composition, not a hidden publication-facing theorem.

For [`G3-O08`](SALVAGE.md#g3-o08-erasing-and-stationary-closed-block-obstruction), Lean checks
the exact paired bit counts, injectivity and nonsingularity of the four-role Parikh matrix, the
arbitrary erasing macro factorization, and its cardinality-four consequence. It also checks the
two complete integer case reductions used by the stationary closed-block theorem. The remaining
kernel-dimension assembly, the nonempty-deletion word argument, and the application to mixed
universal compiler bodies are independently audited in
[`m34-ternary-closed-block-no-go-2026-08-08.md`](audits/m34-ternary-closed-block-no-go-2026-08-08.md).
Accordingly, the exact erasing-macro theorem is publication-facing; the broader closed-return
no-go is not advertised as Lean-checked.

[`G3-O13`](SALVAGE.md#g3-o13-rational-serializer-pumping) closes the finite-control extension at
the paper-audit level. Lean strengthens the checked seam to a bidirectional equivalence between
the binary terminal equation and `consumed(H)·b=c·produced(H)` on every exact stroke history,
including null extensions, and verifies the final natural-number contribution contradiction.
The periodic-insertion lemma, asynchronous-transducer pumping, and three-pulse word-factor audit
are independently reconstructed in
[`m34-rational-serializer-pumping-2026-08-08.md`](audits/m34-rational-serializer-pumping-2026-08-08.md).
The same audit proves [`G3-D01`](SALVAGE.md#g3-d01-bounded-prefix-residuals) by an explicit finite
free-prefix-reduction graph; no Lean declaration currently extracts that generic decision
procedure.

[`G3-D02`](SALVAGE.md#g3-d02-virtually-cyclic-prefix-discrepancy) strengthens the global decision
boundary. Lean checks that equality after arbitrary continuations forces the original prefixes to
be comparable, so a first mismatch is permanent, and proves all four signed residual update laws
and both terminal-boundary tests exactly. The two-power periodicity lemma and reduction of a
finite union of capped periodic rays to one-counter reachability remain independently audited in
[`m34-virtually-cyclic-discrepancy-2026-08-08.md`](audits/m34-virtually-cyclic-discrepancy-2026-08-08.md).
No publication-facing declaration claims the generic decision procedure.

[`G3-D04`](SALVAGE.md#g3-d04-priority-affine-residual-atlas) strictly extends that audited
decision boundary to any finite-dimensional effectively proper affine atlas whose equality guards
test one fixed nested priority of counter prefixes. Lean checks the exact transition macro: debit
the guarded constants, test the initial segment for zero, then restore the constants while adding
the requested translation. It also proves nesting monotonicity. Decidability of the resulting
VASS with nested zero tests is imported from Guttenberg, Czerwiński, and Lasota; the effective
atlas-to-machine assembly and normal-witness decision theorem remain independently audited.

[`G3-D05`](SALVAGE.md#g3-d05-priority-triangular-transfer-atlas) extends that boundary beyond
finite unions of translations. Lean defines one destructive forward fanout, proves that natural
semantics forbids overdrain, and proves that the next nested-prefix exit test forces exactly one
loop per old pivot token. The resulting equivalence identifies the logical reset/transfer with
an ordinary VASS drain loop plus one nested test in both directions. Lean also proves that the
unbounded reset graph is not a finite union of translations, establishing strict extension of
`G3-D04`. Cascading private stages, finite atlas assembly, properness reduction, and VASSnz
decidability remain audited rather than encoded as a new reachability implementation.

[`G3-D06`](SALVAGE.md#g3-d06-functional-phase-transfer-guillotine) closes the functional
private-head source architecture. Lean classifies all eight labeled loopless maps on three
phases, constructs positive rational weights which kill two transfer drifts exactly, and proves
that the remaining drift makes all three one-sided. A separate finite-sum theorem lifts those
phase weights through every nonnegative quotient with positive column support to strictly
positive symbol weights. Lean also checks the two- and three-cycle product inequalities and the
sharp forked two-cycle whose three Parikh drifts remain mixed under every positive weighting. The
bounded-word reachability enumeration induced by the one-sided weight is audited rather than
implemented as a second decision procedure.

[`G3-D07`](SALVAGE.md#g3-d07-pure-phase-fork-closure) closes complete pure two-chamber forks,
including the mixed-drift canonical example. Lean proves that opposite drifts in an additive
relation force a positive diagonal and checks the canonical fork's exact linear equations,
factor-two bounds, residue law, additivity, symmetry, and descent steps. The effective regular
trace reduction to a semilinear additive relation, the finite residue grammar, and the final
decision step are audited. The imported theorem is Bizière and Czerwiński's peer-reviewed
decidability of one-dimensional GVAS reachability. No declaration claims decidability when a
mixed or neutral word survives the return, a consume is empty, or recurrent output splits.

[`G3-C03`](SALVAGE.md#g3-c03-endpoint-prefix-compiler) supplies the exact direct compiler for a
three-production prefix normal system. Lean defines traced execution, proves that every lawful
trace telescopes to its endpoint equation, and proves the converse under endpoint prefix forcing
by reconstructing every intermediate residual. It also checks a three-production underflow
counterexample: the aggregate boundary equation holds although the first rule is inapplicable.
Thus the compiler theorem is publication-facing; existence of an undecidable source satisfying
its hypothesis is not claimed.

[`G3-C04`](SALVAGE.md#g3-c04-head-separated-endpoint-debt) discharges that forcing hypothesis
locally whenever every production emits a nonempty word whose first symbol is absent from the
same production's consumed word. Lean compares the two initial prefixes of an endpoint equality:
if the source ends inside the consumed word, the remaining nonempty debt begins with a consumed
symbol, while the output begins with the forbidden fresh symbol. This contradiction removes the
first underflow, reconstructs the complete trace, and proves endpoint prefix forcing for every
source and target. Universality inside this restricted source class remains open.

[`G3-D03`](SALVAGE.md#g3-d03-one-sided-corrected-drift) is formalized only at its arithmetic
throat: every prefix of a nonnegative corrected-drift trace spends at most the total endpoint
budget. The finite-control potential criterion, accepting-residual bound, exact search graph, and
source-rewriting consequence are independently audited in
[`m34-endpoint-prefix-compiler-2026-08-08.md`](audits/m34-endpoint-prefix-compiler-2026-08-08.md).
No Lean declaration claims the generic decision procedure.

For [`G3-M01`](SALVAGE.md#g3-m01-free-group-discrepancy-engine), the rank-`3m+1` closed-path
basis, the trivial-or-cyclic fixed-subgroup classification, and the rank-zero-or-one equalizer
corollary are audited consequences of Carvalho's explicit inverse transducer. Direct source
inspection also proves the exponent-one equalizer sharpening
`C halts ↔ ∃u, g(u)=h(u) ∧ κ(u)=1` and the global character identity `χ∘g=χ∘h`. Lean does not
reconstruct the transducer or these external consequences.

[`G3-M03`](SALVAGE.md#g3-m03-three-positive-affine-exponent-cover) isolates the exact positive
cover used by that surviving slice. Lean defines the first-generator exponent on `F₂` and the
signed positive weight `#x−#z`, then proves that triangle evaluation preserves them exactly. More
strongly, evaluation from positive words of any prescribed signed weight onto free-group elements
of the matching exponent is surjective. The positive identity spelling `xyz` has weight zero, so
padding preserves both the group value and affine constraint. The Nielsen-Schreier embedding of
Carvalho's source group into the finite-index exponent subgroup and the full-pair `GL₃` no-go
remain audited rather than formal dependencies.

[`G3-O19`](SALVAGE.md#g3-o19-correlated-affine-slice-density) is wholly audited rather than a
Lean dependency. For the synthetic graph `h=id`, `g(a)=a`, `g(b)=b²`, the equalizer and affine
slices are checked by free-product normal form. Zariski density follows from dense projections,
algebraic Goursat, and the unequal projective trace-squared values `16` and `196`; the
dimension-four carrier bound then uses the characteristic-zero representations of
`SL₂×SL₂`. Exact arithmetic reproduces the displayed `4×4` Hankel minor and determinant
`1,197,990`. None of these claims is promoted to the actual Carvalho program graph or to a
same-zero language lower bound.

[`G3-O21`](SALVAGE.md#g3-o21-actual-carvalho-slice-density) is also audited rather than a Lean
dependency. For the actual numbered-state transducer, explicit kernel-character loops give dense
projections; algebraic Goursat and the fixed noncommuting marker subgroup reduce the graph case to
conjugation by the initial discrepancy; `ψ(0ᵐ)=Hᵐ` contradicts that case. Thus every
fixed-character slice of the actual correlated graph is dense under a faithful Schottky
embedding. The representation-theoretic dimension-four conclusion applies only to
algebraically extendable carriers using both coordinates, not to same-zero language rank or
spelling-sensitive/nonalgebraic dynamics.

[`G3-O22`](SALVAGE.md#g3-o22-invertible-fibre-span-rigidity) is formalized at its linear-algebra
core. Lean proves exact transport of positive spelling-fibre spans under every invertible word
transition, transport back under the inverse equivalence, common positive fibre rank, the
rank-one/rank-two dichotomy under a nonzero scalar boundary in dimension three, and equality with
the boundary kernel in the rank-two branch. It also constructs the unital identity-word operator
algebra and identifies its seed orbit with the identity fibre. The finite context-free subspace
saturation algorithm computing that algebra for the triangle cover is audited, not formalized.
No Lean declaration identifies inverse orbit edges with positive generators or claims a positive
`M₃(2)` reduction.

[`G3-O23`](SALVAGE.md#g3-o23-singular-triangle-carrier-collapse) is formalized through literal
two-state rational coordinates. Lean proves that a rank-at-most-one semantic identity loop makes
every group-saturated scalar zero language universal or empty. In dimension three, a nontrivial
singular identity loop therefore has rank two; every letter sandwiched through its image is
invertible, since a singular sandwich and a positive inverse spelling would create another
rank-at-most-one identity loop. Interleaving the identity word gives exact zero equivalence for
all words, including the empty word. Lean chooses a basis of the image, conjugates the carrier to
`Fin 2→ℚ`, supplies a fixed invertible model for the empty language, and specializes the result
to the triangle dichotomy: either all original transitions are invertible or an equivalent
everywhere-invertible two-state carrier exists. Rational Gaussian-elimination effectivity requires
an effective positive inverse-spelling section, fixed explicitly for the triangle cover. The
`F₂` singleton-fibre `PGL₂`/at-most-one Borel-coset sharpening is also audited outside Lean. No
declaration converts group inverses into positive controls or claims `M₂(3)`.

[`G3-O24`](SALVAGE.md#g3-o24-directed-dyck-absorption-collapse) is formalized in the algebra
which owns the cancellation relation. Lean proves direct finiteness for every finite-dimensional
algebra over a field, then lifts it to complete scalar-value contexts and to any selected
zero-context family which separates elements projectively. It also proves the two necessary
failures for an asymmetric zero carrier: the forward product is not a nonzero scalar identity,
and the selected contexts are not globally projectively faithful. The application to the
directed Matiyasevich–Sénizergues stable cone, including its positional redex semantics and
greatest-lower-bound decoder, is source-audited rather than encoded in Lean.

[`G3-O25`](SALVAGE.md#g3-o25-stable-cone-rank-fork) is formalized on both sides. Lean proves
that every separator-bracketed block word factors canonically through the separator image, and
that a one-dimensional image reduces every block word to a product of scalars. A separate exact
matrix countermodel gives positive rank-two `X,X̄`, strict deletion monotonicity in every
nonnegative context with a positive boundary path, noncommuting `u₁,u₂`, and strict scores on all
A4 covers. The countermodel's zero language is deliberately trivial.

The adjacent [`R32-O22`](SALVAGE.md#r32-o22-congruence-blind-free-orbit) obstruction applies to
this residual group-orbit shell: its all-modulus CRT closure now uses actual positive shear words
without claiming
orbit density, decidability, or hardness for rational Borel-coset intersection.

[`D2-D08`](SALVAGE.md#d2-d08-rational-affine-group-orbits) removes the elementary group branch.
Lean defines the rational affine group, its translation kernel, and its action, then proves
multiplier stability, exact correction of a quotient hit by a kernel translation, commutativity
when the translation kernel is trivial, and the resulting common fixed point. The effective
relation-lattice construction of the kernel, principal fractional-ideal quotient, finite search,
and invariant-pair extension are audited rather than executable Lean algorithms.

[`D2-D09`](SALVAGE.md#d2-d09-step-three-shear-height-decision) closes the explicit
profinite-blind step-three shear family by an infinite invariant. Lean proves that every nonzero
alternating syllable from `[1:1]` at least doubles primitive pair height, that every signed
exponent is bounded by endpoint height, and that the recursive action equals the literal
determinant-one matrix product. Coprimality reduces a projective hit to the target pair up to sign,
so target height gives a finite complete search envelope. The enumeration algorithm is audited
rather than implemented as an executable Lean decider.

[`D2-O05`](SALVAGE.md#d2-o05-promised-empty-free-orbit-inverse-cycle) marks the exact boundary of
that height ratchet. Lean proves strict ping-pong for `D(z)=5z` and the transverse parabolic
`U(z)=(-2z+3)/(-3z+4)`, trivial stabilizer of the source `[9:4]`, and faithfulness of the
two-cyclic-factor free-product representation. The nonidentity positive word `UD` fixes `[3:5]`;
conjugating it by a hypothetical source-to-target word proves nonreachability and emptiness of the
target stabilizer coset. Chamber-directed inverse stripping follows `[3:5]→3→[3:5]`, while the
coprime primitive heights follow `5→3→5`. Lean also checks the integral conjugator carrying
infinity to `[9:4]` and disjointness from the target times `Stab(∞)` in those standard
coordinates; restriction of the displayed rational matrices to `PGL₂(ℤ[1/5])` is audited.

[`D2-O06`](SALVAGE.md#d2-o06-bounded-inverse-recurrence-forces-a-stabilizer) identifies the
only possible source of bounded recurrence along a faithful normal-form path. Lean proves that
bounded maximum-coordinate height leaves only finitely many coprime integral representatives.
Two equal representatives reached by distinct group prefixes yield the nonidentity quotient
`gⱼ⁻¹gᵢ` fixing the original target. Consequently a target with trivial stabilizer forces the
primitive heights of every injective-prefix inverse orbit to be unbounded. This removes bounded
free-orbit recurrence as a harder successor to `D2-O05`; it does not decide stabilizer triviality
or unbounded inverse paths.

[`D2-O10`](SALVAGE.md#d2-o10-finite-bounded-prefix-horizon) makes the bounded branch finite.
The integer square containing every primitive pair of height at most `H` has exactly
`(2H+1)²` elements. Hence `(2H+1)²+1` distinct prefixes bounded by `H` already expose a
nonidentity target stabilizer, while a trivial target stabilizer forces height above `H` within
that window. The bound deliberately counts nonprimitive, zero, and opposite-sign pairs; it is a
uniform containing bound, not a sharp ray count.

[`D2-O11`](SALVAGE.md#d2-o11-bounded-branch-nonreachability-certificate) composes that collision
with the unique-coset source invariant. A nonidentity target stabilizer conjugates through any
hypothetical source-to-target transporter to a nonidentity source stabilizer. Hence, under trivial
source stabilizer, a bounded window directly certifies nonreachability. Every window of the
explicit length therefore either escapes above `H` or proves that no transporter exists.

[`D2-O12`](SALVAGE.md#d2-o12-exact-prefix-height-rate) gives the exact finite-family form of
the escape rate. At a trivial-stabilizer target, `N` distinct prefixes represented at primitive
height at most `H` satisfy `N≤(2H+1)²`. Equivalently, `(2H+1)²<N` forces at least one state above
`H`. Reachability from a trivial-stabilizer source transports that stabilizer triviality to the
target. The bound controls a finite-family maximum; it does not make successive heights monotone.

[`D2-O13`](SALVAGE.md#d2-o13-proper-height-escape) upgrades unboundedness to proper escape.
At a trivial-stabilizer target the primitive-state map along injective prefixes is itself
injective. The preimage of every finite height cube is therefore finite, and Lean states the
conclusion as convergence of primitive height to `Filter.atTop`. Each fixed height ceiling has a
last visit, although the theorem supplies neither a computable last-return index nor monotonicity.

[`D2-O14`](SALVAGE.md#d2-o14-proper-false-inverse-ray) proves that proper escape alone is not a
decision invariant. In the same free dilation--parabolic group, the neutral anchor `11/5` and
target `11/25=D⁻¹(11/5)` both have trivial stabilizer and lie outside the fixed source orbit. An
integral determinant-one transporter makes this a promised-empty `UCB₂({5})` coset. Unguided
inverse search still contains the distinct pure-dilation prefixes `D⁻ⁿ`, represented by primitive
pairs `(11,5^(n+2))` of exact height `5^(n+2)→∞`. The false ray is rejected only by directional
chamber information, not by height properness.

The adjacent `G3-S04` Sym² formalization embeds this binary projective incidence in exactly three
coordinates and turns collision into one gapped scalar zero. Its multiplication and rank
theorems make the connection exact, but the squared scalar forgets orientation and consumes the
entire three-state budget. It therefore links the `M₂(3)` incidence core to the `M₃(4)` carrier
geometry without deciding either positive reachability or the inverse-path direction problem.

Lean checks the internal algebra at the positive boundary: three positive letters surject onto
the binary free group; quotient-blind boundaries accepting `g` and `g²` admit a nonempty identity
witness; every injective transition on a finite invariant semantic fibre pumps an identity loop;
and a singular lift over a one-dimensional kernel absorbs every later quotient identity. It also
checks a six-row support certificate proving that any standalone scalar zero test for the
triangle-irreducible spelling language needs at least six states. The exact division is recorded
in [`m34-free-group-discrepancy-2026-08-08.md`](audits/m34-free-group-discrepancy-2026-08-08.md)
and
[`m34-positive-cancellation-obstructions-2026-08-08.md`](audits/m34-positive-cancellation-obstructions-2026-08-08.md).

The internal-sandwich audit retains two unformalized exact obstructions:

| Record | Formalization obligation |
| --- | --- |
| [`MM-O09`](SALVAGE.md#mm-o09-two-state-ternary-prefix-image) | classification of full ternary trees with five leaves and the joint-image argument for exact two-state weighted decoders |
| [`MM-O10`](SALVAGE.md#mm-o10-additive-toggle-fusion-cycle) | idempotent normalization and the identities `F²=I−TP`, `F³=F`, and `rank F=rank F²=3` |

The full-algebra theorems concern their exact physical families only. They do not exclude
same-zero series or another decoder. The reconstruction and promotion boundaries are recorded in
[`audits/internal-sandwich-prefix-algebra-2026-07-25.md`](audits/internal-sandwich-prefix-algebra-2026-07-25.md)
and
[`audits/six-state-sandwich-saturation-2026-07-25.md`](audits/six-state-sandwich-saturation-2026-07-25.md).
`MM-O09` and `MM-O10` remain audited stock rather than publication dependencies; no live
formalization issue is assigned to them.

[`MM-O15`](SALVAGE.md#mm-o15-deletion-first-fibre-fracture) formalizes the local obstruction to
processing the common Neary deletion channel before its letter bit. Lean proves that exact shared
rule/deletion fibre transport forces the `b`- and `c`-rule lower scales to agree, then proves the
body-dependent `c` scale is strictly larger than the fixed scale `27`. This closes only the exact
native lower-fibre merge. It does not exclude a changed same-zero series or the weaker
existence-only scalar interface, which is sufficient by `mortal_adjoin_outer_iff`.

The setter-projective audit now also exposes a kernel-friendly carry theorem:

| Record | Formalization obligation |
| --- | --- |
| [`MM-S03`](SALVAGE.md#mm-s03-centered-setter-carry) | centered integer recurrence, reset representatives, nonresonant valuation-gap update, unit compatibility, two-transfer shape gate, and distinguished-boundary suffix gate |
| [`MM-S04`](SALVAGE.md#mm-s04-reverse-suffix-discrepancy) | reverse cancellation recurrence, exact common-suffix invariant, first-mismatch stopping theorem, and bounded-front-fringe inequalities |
| [`MM-S05`](SALVAGE.md#mm-s05-distinguished-boundary-beta-shell) | normalized boundary discrepancy, single-erasure pole classification, `D_b` strict-fraction bound, forbidden base-three carry pattern, and `D_c` exclusion |
| [`MM-S06`](SALVAGE.md#mm-s06-valuation-one-divisor-normal-form) | gcd reduction, divisor-ray parameterization, coprimality side conditions, and equivalence `Δ=H ↔ P=V` |
| [`MM-M04`](SALVAGE.md#mm-m04-swapped-digit-setter) | parametric nonzero-digit embedding, swapped basis, regular decoder, delimiter powers, mixed separator, and orientation-preserving projective transfer |
| [`MM-S07`](SALVAGE.md#mm-s07-swapped-digit-finite-slope-reduction) | strict sign of the centered coefficient, primitive-slope gcd reduction, effective bounds, rigidity `Δ=H ↔ P=V`, and the two swapped `β`-shell formulas |
| [`MM-S08`](SALVAGE.md#mm-s08-swapped-distinguished-boundary-beta-shell) | swapped carry classification, bounded upper-prefix normal form, and complete exclusion of both distinguished-boundary single-erasure poles |
| [`MM-S09`](SALVAGE.md#mm-s09-canonical-swapped-residue-cannot-hit-a-pole) | canonical discrepancy formula, pole-ratio equation, modulo-`ρ` suffix extraction, and final-erasure contradiction |
| [`MM-S10`](SALVAGE.md#mm-s10-swapped-target-suffix-sieve) | `β+2`-digit pole congruence, swapped lower-suffix grammar, and exclusion of `Δ=ρ−1` |
| [`MM-S35`](SALVAGE.md#mm-s35-first-multi-transfer-trichotomy) | exact upper-length grammar, nonresonant denominator shell, later-pole length balance, resonant singleton unit obstruction, and three-shape first multi-transfer gate |
| [`MM-S42`](SALVAGE.md#mm-s42-swapped-positive-depth-one-extinction) | exact positive-depth-one witness, complete four-fringe classification, `Δ₁`/`Δ₃` residual exclusion, terminal-discrepancy collapse, and compiler-width specialization |
| [`MM-S44`](SALVAGE.md#mm-s44-compiler-envelope-rule-bearing-extinction) | first-role mismatch cylinder, compiler-body lower-code bound, target-pole discrepancy interval, and exact all-erasure survivor theorem |
| [`MM-S50`](SALVAGE.md#mm-s50-long-all-erasure-singleton-extinction) | exact long all-erasure codes and discrepancy, uniform lower bound above twelve, both singleton target bounds, and double-deletion-only frontier theorem |
| [`MM-S52`](SALVAGE.md#mm-s52-double-deletion-raw-ancestry-obstruction) | exact post-`D_c²` normalization, punctuated-code integrality gate, repeated-`D_c²` nonintegrality, and rational/integral carrier-pole equivalence |
| [`MM-S51`](SALVAGE.md#mm-s51-double-deletion-ratio-chamber-extinction) | exact `D_c²` discrepancy chamber, physical role-block ratio gap, and complete expected-shell first multi-transfer extinction |
| [`MM-S55`](SALVAGE.md#mm-s55-physical-role-block-shell-completion) | automatic physical pole shells, coefficient depths, lower-code units, initial-block dichotomy, and shell-free first-multi extinction |
| [`MM-S57`](SALVAGE.md#mm-s57-centered-history-defect-transport) | exact centered continuant, raw-head/ordinary-ray equivalence, last-resonance correction, normalized threshold recurrence, singleton sign split, and ordinary-return adapter |
| [`MM-S59`](SALVAGE.md#mm-s59-multiplicative-threshold-suffix-carry) | multiplicative target cross-product, exact balanced suffix carry, finite fixed-carrier window, Neary erasure/rule contractions, and the erasure-tail carrier-gap cut |
| [`MM-S61`](SALVAGE.md#mm-s61-primitive-carrier-gap-no-go) | exact integral carrier recurrence and gap factor, primitive one- and two-`D_c` distinguished carriers, and counterexamples to bare height and modulus invariants |
| [`MM-S63`](SALVAGE.md#mm-s63-full-tail-last-step-resonance) | primitive congruence units, automatic predecessor unit depth, exact last-block normalization balance, and the full-erasure-tail pole adapter |
| [`MM-S64`](SALVAGE.md#mm-s64-unique-predecessor-cylinder) | exact predecessor-cylinder congruence at a full-erasure-tail pole, literal-`D_c` numerator divisibility, and a sharp distinguished-spine witness |
| [`MM-S68`](SALVAGE.md#mm-s68-backward-numerator-resonance) | backward deep-numerator resonance, exact predecessor cylinder, literal-`D_c` numerator/gap toggle, and the zero-carrier terminal branch |
| [`MM-S69`](SALVAGE.md#mm-s69-sequential-double-deletion-zero-gap-extinction) | exact prefix equation for the distinguished sequential two-`D_c` carrier, modulo-three lower-prefix extinction, denominator size contradiction, and zero-gap physical adapter |
| [`MM-S71`](SALVAGE.md#mm-s71-three-block-backward-frontier) | exact three-block primitive-normalization composition, nonzero full-gap branch, and unique cylinder at the block before two final singleton `D_c` transfers |
| [`MM-O27`](SALVAGE.md#mm-o27-reachable-predecessor-cylinder) | exact width-three ordinary-reset orbit, primitive normalizations, nonzero full-gap successor, and a reachable non-`D_c` predecessor-cylinder witness |
| [`MM-S73`](SALVAGE.md#mm-s73-live-three-block-charge-frontier) | exact predecessor-cylinder preimage, derived three-block live-prefix certificate, literal matched-tail suffix carry, and nonzero charge transport through both singleton `D_c` resonances |
| [`MM-S76`](SALVAGE.md#mm-s76-primitive-target-multiplier-braid) | unique primitive target multiplier, literal prefix-discrepancy braid, unit transfer, and the two-arm first-mismatch residue pullback to the initial cylinder |
| [`MM-O29`](SALVAGE.md#mm-o29-uniform-empty-front-local-rays) | uniform local `D_b;D_c;D_c` backward rays for every empty-front erasure target, exact shell and cylinder formulas, and complete terminal-`c` gap valuation law |
| [`MM-S104`](SALVAGE.md#mm-s104-exact-deletion-c-contraction-chamber) | exact singleton-`D_c` adjugate, primitive `3H` gcd channel, sharp Farey-contraction inequality, and limiting ratio |
| [`MM-S87`](SALVAGE.md#mm-s87-empty-front-backward-chamber-cut) | empty-front seeds lie above `H`, no `b`-leading physical predecessor enters the contraction interval, and the canonical `(R_c,D_b)` pullback has gap below `1/(80ρ)` |
| [`MM-S105`](SALVAGE.md#mm-s105-conditional-post-rcdb-no-reentry) | exact canonical post-`D_c` intercept bounds, affine next-block automaton, and total physical no-reentry after the literal `(R_c,D_b);D_c` history |
| [`MM-S106`](SALVAGE.md#mm-s106-primitive-physical-pullback-cancellation) | exact raw inverse-block coordinates, half-head survival through primitive gcd cancellation, incoming-numerator modulus, and upper-code affine recurrence |
| [`MM-S92`](SALVAGE.md#mm-s92-primitive-empty-front-seed-adapter) | exact positive primitive coordinates for every physical empty-front seed, target-code control of its half-head content, and instantiated raw and post-cancellation pullback criteria |
| [`MM-O30`](SALVAGE.md#mm-o30-primitive-normalization-collapse) | exact width-six local witness in which canonical `(R_c,D_b)` normalization and the following full-channel `D_c` step both contract Farey height |
| [`MM-S93`](SALVAGE.md#mm-s93-universal-contraction-chamber-entry-gap) | equal-spelling chamber-entry classification, uniform relative-gap bound below `1/(80ρ)`, exact post-`D_c` boundary identity, and quotient-scaled intercept ceiling |
| [`MM-S99`](SALVAGE.md#mm-s99-sharp-post-contraction-successor-frontier) | exact `45ρ−5` common prefix, sharp `1/(90ρ−10)` gap, affine successor ceiling, and reduction to the short-lower and width-six critical prefix chambers |

`MM-S08` is now discharged in
[`SwappedSetterSingletonShell.lean`](MatrixMortality/SwappedSetterSingletonShell.lean).
`twoMarkerDiscrepancy_pattern` proves the unique binary carry for `4·3^β−2`;
`singletonB_pole_false` and `singletonC_pole_iff` close the two pole equations; and
`singletonShellPoleWitness_false` composes the equal `2β+1` prefix lengths, physical Neary
factorizations, upper grammar, and lower-language contradiction. The theorem deliberately does
not identify the later two-transfer `D_c^(β+1)→singleton` carrier with the distinguished
boundary. That state is outside its witness and is addressed algebraically by `MM-S50`.
`MM-S42` closes the positive valuation-one one-transfer branch only after a
`PositiveDepthOnePoleWitness` has been assembled. It does not construct that witness from a raw
projective orbit; its suffix equality records physical provenance but is no longer needed after
the target grammar and pole congruence enter the proof. These records therefore narrow the
missing arbitrary-depth theorem but do not prove projective avoidance. Their reconstruction is
[`audits/setter-projective-peeling-2026-07-25.md`](audits/setter-projective-peeling-2026-07-25.md#centered-integer-carry);
the swapped construction is reconstructed in
[`audits/m53-swapped-setter-2026-07-25.md`](audits/m53-swapped-setter-2026-07-25.md);
the depth-one closure is audited in
[`audits/m53-swapped-positive-depth-one-extinction-2026-08-31.md`](audits/m53-swapped-positive-depth-one-extinction-2026-08-31.md);
the singleton-shell promotion is audited in
[`audits/m53-swapped-singleton-shell-formalization-2026-08-31.md`](audits/m53-swapped-singleton-shell-formalization-2026-08-31.md);
the failed unconditional carrier splice is audited in
[`audits/m53-swapped-depth-one-ancestry-2026-08-31.md`](audits/m53-swapped-depth-one-ancestry-2026-08-31.md);
the remaining arbitrary-depth work stays in
[#6](https://github.com/forever-and-ever/math/issues/6).

The boundary-correct setter shear detour is closed in Lean. Record
[`MM-O12`](SALVAGE.md#mm-o12-boundary-calibrated-setter-shear-is-gauge) comprises
`SetterShear.sideBasis_det`, `SetterShear.delimiter_cube`,
`SetterShear.delimiter_square_distinguishedColumn`, and `SetterShear.transfer_tail`. Together
they prove that the side-basis shear changes coordinates but, after physical calibration,
changes neither the internal rank-one separator nor the transfer tail. It therefore cannot
repair the missing arbitrary-depth projective-avoidance theorem.

The decimal hyperbolicity route now has a formal closure boundary. Record
[`MM-O14`](SALVAGE.md#mm-o14-decimal-setter-elliptic-product) proves exact coefficient boxes
for a defect-`11` leading-`b` block and `D_c`; both J-fraction matrices are strictly hyperbolic,
but their product is elliptic. The public declaration is
`SetterJFraction.leadingB_elliptic_pair`. It closes real-cone deductions from individual
hyperbolicity without claiming a false pole orbit.

The decimal arithmetic seam is now kernel-checked. Record
[`MM-S12`](SALVAGE.md#mm-s12-decimal-two-prime-carry) comprises
`DecimalSetterArithmetic.centeredCoordinate_step`, `reciprocalCoordinate_step`,
`successive_pole_shellBalance`, `multiErasure_trace_hasDecimalShell`, and the two singleton
erasure shell theorems. Together they prove the centered and reciprocal carry recurrences, the
exact `(1,1)` and `(β+1,β)` target shells, and the simultaneous valuation balance forced by a
prospective pole. They do not decide the normalized decimal suffix on the surviving `(1,1)`
corridor and therefore do not prove projective avoidance.

Record [`MM-S13`](SALVAGE.md#mm-s13-decimal-first-transfer-extinction) now extinguishes the
entire first-transfer boundary from both centered resets. `DecimalSetterCarry` proves the two
successive-pole identities, simultaneous shell balances, incompatible ordinary-reset singleton
depths, exact `5/7` suffix exhaustion, and the strict prefix intervals separating every false
target. The finite Neary prefix trichotomy joining those declarations remains audited rather
than a single end-to-end Lean theorem. Arbitrary depth begins only after two completed transfers.

Record [`MM-S14`](SALVAGE.md#mm-s14-ordinary-depth-two-shell-forest) classifies every ordinary
depth-two target-shell pair. `DecimalSetterCarry.twoTransferTrace_identity` eliminates the
intermediate denominator, while `twoTransferTrace_shell_of_nonresonant` and
`ordinaryTwo_shellBalance` compare its joint `2`/`5` shell with the prospective target. The
result leaves only the two-role A/A resonance, the all-`c` A/B resonances of lengths `β+1` and
`β+2`, and the all-`c` length-`β` block followed by `D_b` in B/A; B/B is impossible. These gates
do not yet decide the surviving phase words or the distinguished-reset suffix corridor.

Record [`MM-S15`](SALVAGE.md#mm-s15-ordinary-a-to-a-length-two-extinction) closes the first
resonant family. `DecimalSetterChamber.encodedJUpper_in_window`, `lowShell_pole_below`, and
`highShell_pole_above` separate every target pole into two exact rational chambers.
`doubleDeletion_step_in_gap` puts the `D_cD_c` image strictly between them. For `R_cD_c`,
`compiler_ruleDeletionLowerWord_shape` derives the emitted lower prefix and length;
`ruleDeletion_cLeading_avoids_positivePole` and `ruleDeletion_bLeading_avoids_positivePole`
put the two source-prefix images outside `(0,1)`. Together with the shell gate, these
declarations extinguish the ordinary A-to-A depth-two branch. They do not decide A-to-B,
B-to-A, or the distinguished-reset normalized suffix.

Record [`MM-S16`](SALVAGE.md#mm-s16-complete-ordinary-depth-two-extinction) closes both remaining
ordinary families. `DecimalSetterResonance.allC_cLeading_avoids_singletonPole` and
`allC_bLeading_avoids_singletonPole` exhaust every phase word in the two long A/B shells by an
all-deletion/first-rule split. `encodedSingleB_after_repeatedC_avoids_encodedPole` proves the
exact B/A image is above one, while every positive target pole is below one.
`compilerBody_resonanceEnvelope` discharges the body hypotheses for every Neary compiler
instance. Thus no ordinary-reset false pole exists through two completed transfers; the
distinguished-reset suffix corridor remains open.

Record [`MM-S17`](SALVAGE.md#mm-s17-recursive-decimal-carrier) gives the surviving A-shell
corridor an all-depth normal form. `DecimalSetterDepth.peeledNumerator_multi_shell` proves that
`R=NT−10μGVD` has exact shell `(m−1,m−1)` before a multi-role pole, and
`peeledStep_factor` turns its quotient into the next carrier `(N',EN)`.
`depthTwo_suffix_to_peeled` connects this recurrence to the distinguished-reset suffix peel.
`peeledHead_trichotomy` and `bTag_cannot_head_equalDepth` exclude the initial leading-`b`
head. `peeledNumerator_forces_lastDigit` and `peeledLastDigit_twoStep` prove that the
generalized carrier's unit residues form a compatible period-two cycle. Record
[`MM-S18`](SALVAGE.md#mm-s18-length-two-carrier-extinction) removes the former exceptional
transition: `peeledNumerator_twoAdic_deepens` proves that the difference of the two normalized
`2`-adic units cannot remain a unit, and `peeledMultiPole_three_le_length` therefore forces
every non-singleton consecutive multi-pole block to have upper length at least three. The module
then records [`MM-S19`](SALVAGE.md#mm-s19-all-deletion-raw-head-extinction).
`peeledDoubleCHead_unit_shape` classifies every decimal-unit two-`c` raw head as
`1^(β+2−s)0^s`, with `1≤s≤β−1` and its exact integer code identity.
`allCDeletion_peeledDoubleCHead_shell_impossible` composes that grammar with two exhaustive
mixed-prime cuts and excludes every all-`D_c` block of length at least three from reaching a
later multi-role pole. Together with `MM-S18`, this removes the complete all-deletion family
at admissible non-singleton lengths from the initial raw-head grammar. The module does not
identify later product residuals with raw encoded heads or exclude rule-bearing or
`D_b`-containing first blocks. Record
[`MM-S20`](SALVAGE.md#mm-s20-singleton-carrier-classification) closes its local singleton
classification: `peeledSingletonToMulti_impossible` and
`peeledSingletonToSingleton_impossible` eliminate both physical singleton-current branches,
while `exists_decimalUnitCarrier_multiToSingleton_iff` proves that an unrestricted rational
decimal-unit carrier reaches a singleton target exactly when `m≥β+3`. The latter construction
is an abstraction barrier, not a setter counterexample: encoded reachability of the constructed
carrier remains open. Record [`MM-S22`](SALVAGE.md#mm-s22-gap-factor-quotient-gate) intersects
that abstract branch with the physical recursive ancestry. For `q=2·10^β−7`,
`DecimalSetterAncestry.gapClean_multiToSingleton_quotientGate` proves that a primitive integral
carrier with `gcd(q,N)=1` can reach a singleton only if `V₂=qW` and
`P₂+(G/9)W≡μ10^m (mod q)`. The fixed coefficient and singleton digit are discharged inside the
theorem by exact coprimality proofs; shared-factor carrier numerators and the emitted-code
quotient language remain open. Record [`MM-S24`](SALVAGE.md#mm-s24-factorwise-gap-ancestry)
removes the false dichotomy hidden in that wording: `q` may be composite. For every `r∣q`,
`carrierFactor_dvd_next_iff` proves `r∣N' ↔ r∣NV`, and `primeFactor_dvd_next_iff` identifies
lower codes as the only first-entry channel for gap primes. The initial two-`c` head is not
divisible by the full gap. If `q=rs` and `gcd(r,N)=1`,
`carrierFactor_multiToSingleton_quotientGate` forces `V₂=rW` and
`s(P₂−μ10^m)+gW≡0 (mod r)`. Proper factors already present in `N` therefore remove only their
own gate, not every gap-factor constraint. Record
[`MM-S26`](SALVAGE.md#mm-s26-exact-raw-head-prime-support) makes the initial support exact.
For a unit two-`c` raw head `H` with terminal run length `s`,
`DecimalSetterAncestry.gapFactorDivisor_coprime_nine` proves that every `r∣q` is coprime to
nine, and `rawHead_factor_iff` then proves `r∣H ↔ r∣2·10^s+1743`. The initial contamination
question is therefore a one-parameter exponential divisibility problem; later lower-code entry
remains open. Record [`MM-S27`](SALVAGE.md#mm-s27-reciprocal-raw-head-support) sharpens that
exponential to the complementary suffix length:
`rawHeadBoundary_factor_iff` and `rawHead_factor_iff_reciprocal` prove
`r∣H ↔ r∣249·10^(β−s)+1`. The corresponding gap and reciprocal-support occurrences have the
same exact shift condition `r∣10^k−1`. This is a classification, not an exclusion:
`fortyThree_dvd_widthFive_rawHead` proves that the physical width-five head `5555557` and
`q=199993` share the proper factor `43`. Theorems `fortyThree_period_iff` and
`fortyThree_support_shift_iff` prove that terminal-run-one support occurs exactly at widths
congruent to five modulo `21`; `fortyThree_support_periodic` records the resulting infinite
family. Record [`MM-S31`](SALVAGE.md#mm-s31-gcd-saturated-singleton-gate) removes the remaining
coprimality branch from the singleton gate. For `c=gcd(q,N)`, `r=q/c`, and `N₀=N/c`,
`carrierGcdQuotient_multiToSingleton_quotientGate` derives the canonical factorization and
coprimality internally, then forces `V₂=rW` and
`c(P₂−μ10^m)+gW≡0 (mod r)`. Partial gap-prime or prime-power contamination therefore weakens
the modulus exactly to `q/gcd(q,N)`; it does not erase the gate.

Record [`MM-S28`](SALVAGE.md#mm-s28-arbitrary-history-gap-support-saturation) removes the
remaining support bookkeeping. `GapCarrierHistory.prime_dvd_final_iff` iterates the exact
one-step law over arbitrary finite histories, and `GapCarrierHistory.gapSupportSaturated_iff`
identifies final divisibility by `rad(q)` with initial-or-emitted support for every prime `p∣q`.
The language-side obstruction then fails maximally: `gapFactor_dvd_allEraseLowerCode` applies
Euler's theorem at width `φ(|q|)` and proves that the physical block `D_c^φ(|q|)` has lower code
divisible by the full primitive gap. This does not prove that the block is reachable after the
distinguished entry; it redirects the residual to encoded-entry reachability with upper-code
and complete suffix information retained.

Record [`MM-S32`](SALVAGE.md#mm-s32-entry-support-saturator-extinction) cuts the first such
reachability test. `entrySaturationWidth` triples the Euler width, preserving full-gap
divisibility while forcing length at least three. `entrySaturator_rawHead_shell_impossible`
then instantiates `DecimalSetterDepth.allCDeletion_peeledDoubleCHead_shell_impossible` and
excludes this universal all-`D_c` saturator as the first transition from a lawful two-`c` raw
head to another multi-role pole. Rule-bearing and `D_b`-containing first saturators, singleton
targets, and later generalized product-residual carriers remain open.

Record [`MM-S33`](SALVAGE.md#mm-s33-leading-d_b-support-saturator-extinction) removes one
`D_b`-containing family. `DecimalSetterDepth.allCDeletion_peeledDoubleCHead_not_fiveAboveWidth`
proves the stronger fact that the all-`D_c` raw residual is not divisible by `5^(n+1)` for any
`n≥1`.
`DecimalSetterAncestry.leadingB_punctuatedUpper_code_perturbation` proves the exact marker
shift `P_b=P_c+μ10^(n+β+1)`, while `leadingBEraseLowerCode_eq_allEraseLowerCode` preserves the
literal lower word. At `n=entrySaturationWidth β`, the lower code contains the full gap and
`entryLeadingBErase_rawHead_shell_impossible` excludes the required depth-`n+β` shell. This
does not cover a nonleading `D_b`, a rule-bearing block, a singleton target, or a later
generalized carrier.

Record [`MM-S39`](SALVAGE.md#mm-s39-second-position-d_b-raw-head-extinction) first extends the
cut to every all-erasure block `D_cD_bD_c^t`. Record
[`MM-S40`](SALVAGE.md#mm-s40-first-beta-plus-one-position-d_b-extinction) subsumes that position.
`allCDeletion_regularRawHead_not_fiveAboveWidth` and
`allCDeletion_firstRawHead_not_fiveAboveWidth` separately prove that every all-`D_c` residual of
width `n` fails divisibility by `5^(n+1)`; the latter retains the exceptional-head three-way
exponent split. `aboveWidthUpperPerturbation_peeledDoubleCHead_shell_impossible` consumes this
stronger baseline. `tenPower_dvd_positionedB_punctuatedUpper_code_sub` factors an arbitrary
one-`D_b` change through its exact suffix of length `t+β+2`, while
`positionedBEraseLowerCode_eq_allEraseLowerCode` preserves the lower word. The composed theorem
`positionedBErase_rawHead_shell_impossible` excludes every prefix width `a≤β`, and
`gapFactor_dvd_positionedBEraseLowerCode_of_width_eq_entry` preserves full-gap support at the
entry width.

Record [`MM-S45`](SALVAGE.md#mm-s45-exceptional-late-one-d_b-boundary) closes all positions at a
regular raw head. `DecimalSetterDepth.allCDeletion_regularRawHead_not_fiveAtBeta` strengthens
the baseline to `5^β∤R_c`, and `betaDeepUpperPerturbation_regularRawHead_shell_impossible`
transfers that cut through any one-`D_b` upper perturbation.
`DecimalSetterAncestry.positionedBErase_regularRawHead_shell_impossible` consumes the exact
physical suffix factorization. Finally, `positionedBErase_shell_forces_exceptionalLate`
combines it with `MM-S40` and proves that every surviving shell has `prefixWidth>β` and the
exceptional terminal-run-`β−1` raw-head identity.

Record [`MM-S47`](SALVAGE.md#mm-s47-global-one-d_b-raw-head-extinction) kills that final tail.
`allCDeletion_firstRawHead_residueNormalForm` exposes the two exceptional-head coefficients
`C≡2` and `B≡1 (mod 5)`. The exact positioned perturbation has coefficient `D≡2`, while the
head and gap are also `2` modulo `5`. The theorem
`exceptionalRawHead_lateUpperPerturbation_shell_impossible` compares all three exact depths,
including both resonance arms and their corner. The physical specialization and
`positionedBErase_rawHead_shell_impossible_allPositions` exclude a sole `D_b` in every
all-erasure position.

Record [`MM-S49`](SALVAGE.md#mm-s49-nonempty-marker-all-erasure-extinction) absorbs arbitrary
marker superpositions into the unique rightmost `D_b`. For `w=u·b·c^t`,
`rightmostB_punctuatedUpper_code_sub_eq` factors the entire upper difference at depth
`t+β+2`, and `rightmostBUpperCoefficient_sub_two_dvd_five` proves its coefficient is always
`2` modulo `5`, independent of earlier markers in `u`. The identity
`|tagEncode_β(w)|=|w|+#_b(w)(β+1)` fixes the prospective pole at physical depth
`|tagEncode_β(w)|-1`; its divisibility descends to the three obstruction thresholds. The
theorem `letterErase_rawHead_shell_impossible_of_b_mem` combines the early, regular-head, and
exceptional-head cuts and excludes every all-erasure word with nonempty `D_b` support.

Record [`MM-S53`](SALVAGE.md#mm-s53-complete-all-erasure-first-entry-extinction) closes the
entire non-singleton all-erasure first-entry grammar. The remaining two-role pure-`D_c` case
has trace shell `(1,1)`, but `peeledNumerator_twoAdic_deepens` forces its raw residual strictly
deeper at two. `letterErase_rawHead_multi_shell_impossible` combines this boundary with
`MM-S19` for longer pure-`D_c` words and `MM-S49` for every word containing `D_b`. Hence every
surviving distinguished raw-head-to-multi block contains a rule tile.

Record [`MM-S54`](SALVAGE.md#mm-s54-rightmost-rule-phase-toggle-trichotomy) opens that remaining
rule grammar at its unique rightmost rule. Erasing every phase preserves the upper spelling,
while the lower-code difference factors as `10^s K`, where `s` is the erasure-tail width. The
coefficient is `550`, `480`, or `780` modulo `1000` according as zero, one, or at least two
roles precede the rule. Thus the outer cases have exact shells `(s+1,s+2)` and `(s+2,s+1)`;
the middle case has exact five-depth `s+1` and at least `s+3` factors of two. The raw residual
inherits these depths through `G(H−10μ)`. As a first extinction consequence,
`leadingRuleC_rawHead_multi_shell_impossible` excludes every `R_cD_c^s`, `s≥1`, first block.

Record [`MM-S56`](SALVAGE.md#mm-s56-exact-rule-resonance-grammar) assigns the all-`D_c`
comparison residual its exact five-depth. A regular raw head with final-seven width `h` has
depth `min(n,h+1)`; the exceptional head has depth `min(n,2β−1)`. Combining this frontier
with the rightmost-rule phase depth and the exact rightmost-`b` upper depth
`t_b+β+2` replaces every `b`-bearing spelling by a minimum-resonance equation. For pure
`c` words, a surviving rightmost rule is either in position two or has erasure-tail width
exactly `h` at a regular head and `2β−2` at the exceptional head. The arithmetic classifier
also collapses every regular `b`-bearing resonance to the same `s=h` arm; only three explicit
exceptional relative-position arms remain.

Record [`MM-S60`](SALVAGE.md#mm-s60-complete-b-bearing-rule-entry-extinction) closes every one
of those b-bearing arms by retaining normalized leading coefficients. At the exceptional head,
scaling by `45` gives base coefficient `2`, or `4` at `n=2β−1`, and coefficient `2` on both
the rightmost-`b` and phase perturbations; no minimum-depth subset cancels modulo five. At a
regular head, scaling by `81` gives coefficient `2^h` on both tied arms, whose sum remains a
unit, while the marker arm is deeper. The physical theorem
`bBearingRightmostRule_rawHead_shell_impossible` consumes the complete `MM-S56` position
grammar. The all-`c` position-two boundary and the exact later-frontier resonances remain.

Record [`MM-S62`](SALVAGE.md#mm-s62-all-c-position-two-rule-extinction) closes the position-two
boundary by combining its two-adic and five-adic profiles. With block width `n=t+2`, the phase
perturbation is divisible by `2^n` and has exact five-depth `n−1`. Before either raw-head
frontier, the all-erasure companion is also divisible by `2^n`; beyond it, the companion has
strictly shallower exact five-depth. The physical equal-depth shell is impossible in both
regimes. Composing this obstruction with `MM-S56` leaves only the later all-`c` tail widths `h`
and `2β−2`.

Record [`MM-S65`](SALVAGE.md#mm-s65-complete-all-c-rule-entry-extinction) closes both later
frontiers. At a regular head, the `81`-scaled all-erasure and phase arms have equal normalized
residue `2^h`; their sum remains a five-adic unit at depth `h+1`, below the physical target. At
the exceptional head, the `45`-scaled base coefficient is `2` or `4` and the phase coefficient
is `2`; their sum is `4` or `6` modulo five at depth `2β`, again below the target. Thus every
all-`c` rightmost-rule first entry is impossible. Generalized carriers and singleton targets
remain separate.

Record [`MM-S66`](SALVAGE.md#mm-s66-complete-rule-bearing-first-entry-extinction) performs the
exhaustive two-letter split. A rightmost-rule word containing `b` is impossible by `MM-S60`;
one without `b` consists entirely of `c` and is impossible by `MM-S65`. Consequently no
rule-bearing block carries the distinguished two-`c` raw head into a multi-role pole.

Record [`MM-S67`](SALVAGE.md#mm-s67-complete-distinguished-first-entry-extinction) performs the
exhaustive phase split on an arbitrary physical role block. A word with no rule is exactly the
letterwise all-erasure block and dies by `MM-S53`. Otherwise it factors at its unique rightmost
rule, with only erasures afterward, and dies by `MM-S66`. Thus no non-singleton first block
carries the distinguished two-`c` raw head into another multi-role pole.

Record [`MM-S74`](SALVAGE.md#mm-s74-triple-free-bridge-frontier) completes the outer algebraic
mortality normal form. `bridgeScalar_append_delimiter_cube` factors a bridge coefficient at any
`S³`; recursive descent extracts a contiguous cube-free zero chunk from every zero matrix word.
`CoreSpelling` parses its boundary-trimmed core into `S²`-separated blocks and proves the exact
three-coordinate execution. `CoreSpelling.zero_frontier` excludes a lone root block and leaves
exactly a singleton erasure target, a non-singleton target over one root block, or a
non-singleton target over a deeper history. `isMortal_iff_exists_parsedZeroFrontier` is the full
converse equivalence, and `mortalityProblem_mortal_iff_exists_parsedZeroFrontier` transports it to
the cleared integer family. The remaining theorem must identify or exclude the arbitrary
square-reset source; `MM-S67` covers only its distinguished two-`c` raw-head specialization.

Record [`MM-S77`](SALVAGE.md#mm-s77-shallow-generalized-raw-head-adapter) computes the exact
one-root square reset. With `H` the full punctuated source upper code and
`Δ=μ·10^|upper|−H`, a shallow pole is equivalent to
`gap(10^β)·P·H=lift(10^β)·V·Δ`. A parser-lawful rule-ended source makes `H` a decimal-seven unit
and `Δ` a decimal-three unit. This supplies the physical equation and both root shells without
identifying the full root with `MM-S67`'s peeled two-`c` head.

Record [`MM-S79`](SALVAGE.md#mm-s79-minimum-body-lawful-shallow-pole) shows that the generalized
equation cannot be excluded indiscriminately. At `|body|=β−1`, the target
`R_c::body.map D` has literally equal punctuated upper and lower words, while the source `[R_c]`
has `9H=lift` and `9Δ=gap`. It therefore occupies the exact shallow `MM-S74` frontier. The tag
source already halts and this target is its unique terminal spelling, so the pole is lawful.
Compiler-emitted bodies have length `(safetyBound·β+1)(β−1)>β−1` and remain outside this slice.

Record [`MM-S81`](SALVAGE.md#mm-s81-one-r_c-root-terminal-normalization) removes the minimum-body
restriction from the root normalization. For every body and target,
`HitsSquarePole target [[R_c]]` is equivalent first to equality of its boundary codes and then,
by radix-ten code injectivity, to the literal Neary terminal equation. Hence the complete
one-`R_c` shallow-root pole language is lawful; malformed shallow roots must have another
rule-ended spelling.

Record [`MM-S37`](SALVAGE.md#mm-s37-decimal-three-shape-frontier-extinction) separates the
ternary and decimal first-multi-transfer fronts. The single theorem
`DecimalSetterDepth.firstMultiTransfer_threeShapeFrontier_impossible` consumes the three role
shapes left by the swapped ternary gate. `peeledMultiPole_length_ne_two` kills the two-`c`
multi-to-multi case. `peeledMultiToSingleton_beta_add_three_le` kills the `(β+1)`-`c`
multi-to-singleton case. `peeledSingletonToSingleton_impossible` kills the `D_b`-to-singleton
case without its preceding two-`c` hypothesis. The theorem does not assert that the ternary
trichotomy classifies decimal orbits; longer generalized decimal carriers remain open.
Record [`MM-S35`](SALVAGE.md#mm-s35-first-multi-transfer-trichotomy) returns to the swapped
ternary candidate and formalizes the first genuinely multi-transfer cut. `upperLength_eq` counts
one symbol per role and one extra block of `β+1` symbols per `b` role. Together with the two pole
shells, `pole_length_balance` reduces every nonresonant later pole to one of three shapes:
`cc` before a multi-role target, `c^(β+1)` before a singleton, or `cc` followed by the literal
singleton `D_b` before a singleton. `resonantSingleton_nextY_hasValue` proves that the only
equal-depth branch creates no additional carry, and `resonantSingleton_pole_false` excludes its
later pole. `firstMultiTransfer_trichotomy_of_pole` packages both branches for physical swapped
codes. The three surviving shapes remain reachability problems; the theorem does not settle
`M₅(3)`.

Record [`MM-S38`](SALVAGE.md#mm-s38-two-c-singleton-b-extinction) kills the third shape.
`swappedUpperCode_double_c` and `upperLength_double_c` show that every phase assignment on the
initial two `c` roles enters the branch with the same punctuated upper code `14ρ−1` and upper
length two. `twoC_then_singletonB_avoids_singleton_pole` substitutes the literal middle `D_b`
and factors the two singleton-target equations into one cubic and one quintic. Shifting
`ρ=t+27` makes every coefficient strictly positive, so both pole expressions are negative.
Only `cc→multi` and `c^(β+1)→singleton` survive this cut.

Record [`MM-S44`](SALVAGE.md#mm-s44-compiler-envelope-rule-bearing-extinction) removes every
rule-bearing phase from those two branches. `ruleBearing_allC_avoids_pole` first bounds the
signed mismatch of the initial punctuated upper code by its leading role letter. The compiler
body conditions `|body|≥β−1` and `head(body)=b` then force every middle `R_c` lower code above
`9ρ²·3^(n−1)`. Against the all-`c` upper bound, the normalized discrepancy is at most zero for
a `c`-leading first block and greater than `3μ` for a `b`-leading first block, while any physical
target pole requires the open interval `(0,3μ)`. The packaged theorem
`firstMultiTransfer_pole_forces_all_erasure` composes this cylinder with `MM-S35` and `MM-S38`:
the only remaining first multi-transfer middles are literal `D_c²` and `D_c^(β+1)`.

Record [`MM-S50`](SALVAGE.md#mm-s50-long-all-erasure-singleton-extinction) removes the long
branch. `allDeletionC_long_transferDiscrepancy` computes `V_m=3ρ−1`,
`2P_m=9ρ²+ρ−2`, and the exact discrepancy after `D_c^(β+1)`. The full upper cylinder gives
`q<1`; a positive shifted cubic then forces `Δ>12`. The singleton `D_c` and `D_b` pole equations
force respectively `Δ=6μ/ρ<12` and `Δ=6Hμ/(ρB)<12`, contradictions. The composed theorem
`firstMultiTransfer_pole_forces_doubleDeletion` leaves only literal `D_c²` before a depth-one
target.

Record [`MM-S51`](SALVAGE.md#mm-s51-double-deletion-ratio-chamber-extinction) removes this last
branch without imposing the integral raw-fringe interface. For `D_c²`, the full incoming upper
cylinder places the exact discrepancy between the two rational thresholds equivalent, under the
following-pole equation, to

```text
2/3 < V_t/P_t < 3/4.
```

`roleBlock_avoids_middle_ratio` proves that no physical swapped Neary target has a code ratio in
this chamber. Nonzero ternary bounds first force the lower word length to equal the punctuated
upper length or trail it by one. Exact leading prefixes exclude both cases; a leading `D_c` in
the second case cancels and is stripped inductively. `firstMultiTransfer_pole_false` composes
this ratio gap with `MM-S50`, so the complete expected-shell first multi-transfer interface is
empty for `β≥6`. This does not itself prove the global earliest-pole reduction needed for
projective avoidance.

Record [`MM-S52`](SALVAGE.md#mm-s52-double-deletion-raw-ancestry-obstruction) proves that the
shell does not supply that ancestry. If the first block has upper length `m` and punctuated code
`P`, `afterDoubleCDiscrepancy_eq` computes the exact post-`D_c²` normalization. Integrality
forces `P∣8Hμ·3^m`; `swappedUpperCode_mod_three` cancels the upper power and leaves
`P∣8Hμ`. For the locally physical repeated block `first=D_c²`, one has `P=14ρ−1`, and an exact
remainder identity forces this number to divide `864`, which is impossible for every `β≥3`.
Thus that state is neither integral nor a difference of raw swapped codes. The theorem does not
claim that this repeated state is reachable from the distinguished entry, so it refutes only an
unconditional local adapter. `carrierPole_iff_rationalDepthOnePole` supplies the maximal
algebraic bridge under a nonzero normalization denominator, and
`carrierPole_iff_positiveDepthOnePole` proves that an integral specialization is exactly the
`MM-S42` pole equation. Raw factorization and suffix ancestry remain separate witness fields;
the actual `D_c²` pole is attacked directly in `MM-S51`.
Record [`MM-S55`](SALVAGE.md#mm-s55-physical-role-block-shell-completion) removes the remaining
abstract arithmetic hypotheses from that interface. Every role block ends in an erasure, so its
swapped lower code is a `3`-adic unit. For a multi-role block, both physical codes are eight
modulo nine and its centered coefficient is six modulo nine, hence has exact depth one. A
singleton role block is necessarily `D_b` or `D_c`; the closed coefficient factorizations give
exact depth `β`. Thus `roleBlock_arithmeticShell` constructs the shell, coefficient valuation,
and lower unit from `IsRoleBlock` alone. The only role block of upper length one is literal
`D_c`; `physicalFirstMultiTransfer_pole_false` excludes every other physical first block using
only the compiler envelope and exact centered pole equation. The unresolved global problem is
later history: a general fold state is not known to reinitialize to this special first-transfer
form.

Record [`MM-S57`](SALVAGE.md#mm-s57-centered-history-defect-transport) identifies the exact
failure of that reinitialization. The four-coefficient `CenteredContinuant` acts exactly as an
arbitrary block fold. If `D(x,y)=y−Rμx` is the ordinary-reset defect and
`ε_z(x,y)=A_zy−RP_zx` is the raw-head defect for one block, then Lean proves
`ε_z(T_z(x,y))=−A_zHV_zD(x,y)`. Hence a later completed block lies on its canonical raw-head ray
if and only if the preceding history genuinely returned to the ordinary ray; the distinguished
reset misses it by exactly `R²`. More generally, every later pole splits into the canonical
first-multi residual plus one explicit multiple of `D`. If `D=0`, the shell-free `MM-S55`
theorem applies and gives a contradiction. The surviving global problem is therefore the
nonzero history-defect correction, not an omitted shell constructor. Normalizing by the live
denominator gives one exact Möbius recurrence for `δ=D/y`; a target is a pole exactly at
`δ=(R/H)(P/V)`. Terminal equality is the distinguished threshold `R/H`. The singleton images
`D_c` and `D_b` straddle zero, formally excluding a one-sided sign trap.

Record [`MM-S59`](SALVAGE.md#mm-s59-multiplicative-threshold-suffix-carry) restores exact suffix
ancestry without falsely identifying a later carrier with a raw code difference. Writing the
projective defect coordinate as `(R/H)(n/d)`, any target pole cross-multiplies to `dP=nV`.
Reading aligned swapped-ternary suffixes backwards yields an exact balanced carry whose states
remain in `[-(|n|+|d|), |n|+|d|]`. The reversed Neary erasure and rule blocks act by
`c+2(d−n)=3c'` and `c+26d−14n=27c'`. If a target ends in `β` erasure tiles, the common
all-erasure suffix forces `3^β ∣ d−n`; the strict gap bound `|d−n|<3^β` therefore forces
`d=n`, target-code equality, and `TagHaltsFrom`. Its finite carry window depends on the primitive
carrier height and is not a uniform quotient over arbitrary histories.

Record [`MM-S61`](SALVAGE.md#mm-s61-primitive-carrier-gap-no-go) tests whether centered
reachability itself supplies the missing gap condition. Lean lifts the Möbius update to the exact
unreduced integer recurrence
`n'=H((P−μA)d−Vn)`, `d'=R(Pd−Vn)` and factors its raw gap as
`d'−n'=μ(HAd−3(Pd−Vn))`. The normalized obstruction is real. From the distinguished reset, one
literal `D_c` has an explicit coprime carrier with primitive gap `μ>ρ`; a second `D_c` has an
explicit coprime carrier with primitive gap `ρμ`. The first carrier refutes the universal bound
`|d−n|<ρ`, while the second refutes bare nondivisibility by `ρ`. Neither state is a pole. The
remaining theorem must therefore combine carrier normalization with target-language
compatibility or earliest-pole ancestry.

Record [`MM-S63`](SALVAGE.md#mm-s63-full-tail-last-step-resonance) performs that coupling for a
full erasure tail. If a primitive predecessor crosses one physical block, the raw successor is
`s(n',d')`, and primitive `(n',d')` reaches a nonterminal full-tail pole, then Lean first derives
that both predecessor and successor denominators are `3`-adic units. Writing `g=v₃(s)` and
`a=upperLength(block)`, the raw denominator has depth `g`, while the two terms of the exact gap
obstruction have depths `a` and `g+1`. The target suffix gives a nonzero output gap of depth at
least `β`. Unequal summand depths would survive below the required total depth, so the last step
must satisfy `a=g+1`. This converts the failed carrier-only bound into one exact target-coupled
normalization resonance; excluding that resonance remains open.

Record [`MM-S64`](SALVAGE.md#mm-s64-unique-predecessor-cylinder) converts the resonance into a
high-precision constraint on the preceding primitive carrier. With
`E=P_zd−V_zn`, `a=upperLength(z)`, and raw successor scale `s`, a nonterminal pole whose target
ends in `β` erasure tiles forces

```text
v₃(s)=a−1,      3^(a+β−2) ∣ E−3^(a−1)Hd.
```

For literal final `D_c`, this reduces to `3^(β−1)∣n`. Lean also proves that the distinguished
one-`D_c` carrier realizes this numerator divisibility, so the result selects a backward
cylinder but does not empty it. A generic physical role block has only one final erasure tile;
the full-tail hypothesis is not a hidden global earliest-pole reduction.

Record [`MM-S68`](SALVAGE.md#mm-s68-backward-numerator-resonance) pulls that cylinder through
the preceding block. A nonzero primitive successor numerator divisible by `3^(β−1)` forces the
preceding denominator to be a unit, the discarded scale depth to equal the complete preceding
upper length `a`, and

```text
3^(a+β−1) ∣ (P_we−V_wm)−μ3^a e.
```

For literal `D_c`, this is exactly `3^β∣e−m`. The numerator-zero fork is proved terminal rather
than assumed away. Consequently, a full-tail pole after two final literal `D_c` blocks either
gives `TagHaltsFrom` or forces the carrier before the pair to be one modulo `3^β`. This is the
first exact backward toggle between the numerator and gap cylinders; it still does not classify
the first non-`D_c` predecessor or remove the full-tail restriction.

Record [`MM-S69`](SALVAGE.md#mm-s69-sequential-double-deletion-zero-gap-extinction) eliminates
the zero-gap survivor of that toggle. For the explicit primitive carrier after two sequential
singleton `D_c` transfers, a full-tail threshold reduces to

```text
d₂U−n₂L=μ(3^β−1).
```

All fixed terms and the marker-ending upper prefix are one modulo three, forcing `3∣L`. A
nonempty swapped word is never divisible by three, so `L=0`; then the equation contradicts the
strict bound `d₂>μ(3^β−1)`. Lean identifies every primitive represented zero-gap state with a
scalar copy of the distinguished raw-head ray and composes the no-go. The resulting two-block
pullback exposes either `TagHaltsFrom` or a nonzero full-gap predecessor. This theorem concerns
two separate singleton transfers, not the single `[D_c,D_c]` block handled by `MM-S51`.

Record [`MM-S71`](SALVAGE.md#mm-s71-three-block-backward-frontier) closes the composition seam
immediately before those two transfers. Starting from an explicitly normalized primitive
transition through a physical role block `w`, it retains the two subsequent singleton
normalizations and the final primitive carrier. A nonterminal full-tail pole then either gives
`TagHaltsFrom` or forces the intermediate gap to be nonzero and divisible by `3^β`; the
predecessor-cylinder theorem yields

```text
upperLength(w)=v₃(s)+1,
3^(v₃(s)+β−1) ∣ (P_we−V_wm)−3^(v₃(s))He.
```

This is the exact cylinder to consume at the first non-`D_c` block, not its extinction. The
target must still contain a full `β`-erasure tail.

Record [`MM-O27`](SALVAGE.md#mm-o27-reachable-predecessor-cylinder) proves that no block-local
extinction is possible. At `β=3`, body `bbcc`, the ordinary-reset history
`[R_c,D_c]²` reaches an explicit primitive carrier. A third `[R_c,D_c]` normalizes by `−3`,
has nonzero primitive gap divisible by `27`, and satisfies the `MM-S71` cylinder modulo `27`.
All coordinates, gcd claims, and recurrence equations are closed numeral proofs. The witness is
not a pole, so target carry and earliestness remain available and necessary.

Record [`MM-S73`](SALVAGE.md#mm-s73-live-three-block-charge-frontier) restores those data to the
three-block pullback. It factors the initial cylinder, the first full gap, the middle deep
numerator, and the peeled final gap by their exact powers of three; the four nonzero quotients
obey

```text
μk₀=−u₀q₀,      u₁k₁=H(2q₀−d₀),      u₂q₂=2μk₁.
```

The last quotient retains the discarded target prefixes, and the literal balanced carry after
the matched erasure tail is `(3^β−1)q₂`. Deep-cylinder and primitive-denominator lemmas, together
with exact denominator transport, prove that every boundary in the three-block window is live;
this local projection of earliestness is a conclusion, not an added premise. The remaining task
is to contradict the derived braided target-carry equation using Neary prefix ancestry or to
remove the full-tail target restriction.

Record [`MM-S76`](SALVAGE.md#mm-s76-primitive-target-multiplier-braid) consumes the first layer of
that prefix ancestry. A primitive target cross-product has one unique common multiplier `λ`; the
matched-tail code factorizations prove that `λ` is a three-adic unit and that the discarded
prefix discrepancy equals `λq₂`. The final unequal digit makes that discrepancy a unit without
any pole hypothesis; the braid forces the initial residual to be a unit. Lean then pulls the
same digit through both deletion denominators and the initial physical denominator.
The survivor is the explicit fork `front=[] => 3∣k₀` or
`front≠[] => k₀≡e₋₁ (mod 3)`. Both carrier residue patterns have computationally reachable local
witnesses, none a pole. For the finite empty-front target Lean additionally proves
`3^β−1=λd₂`, `λ∣(3^β−1)`, and `|d₂|≤3^β−1`; all eight width-three targets still survive the
remaining local equations. A strict cut must therefore use global reachability or longer
target-prefix ancestry.

Record [`MM-S28`](SALVAGE.md#mm-s28-arbitrary-history-gap-support-saturation) removes the
remaining support bookkeeping. `GapCarrierHistory.prime_dvd_final_iff` iterates the exact
one-step law over arbitrary finite histories, and `GapCarrierHistory.gapSupportSaturated_iff`
identifies final divisibility by `rad(q)` with initial-or-emitted support for every prime `p∣q`.
The language-side obstruction then fails maximally: `gapFactor_dvd_allEraseLowerCode` applies
Euler's theorem at width `φ(|q|)` and proves that the physical block `D_c^φ(|q|)` has lower code
divisible by the full primitive gap. This does not prove that the block is reachable after the
distinguished entry; it redirects the residual to encoded-entry reachability with upper-code
and complete suffix information retained.

Record [`MM-S32`](SALVAGE.md#mm-s32-entry-support-saturator-extinction) cuts the first such
reachability test. `entrySaturationWidth` triples the Euler width, preserving full-gap
divisibility while forcing length at least three. `entrySaturator_rawHead_shell_impossible`
then instantiates `DecimalSetterDepth.allCDeletion_peeledDoubleCHead_shell_impossible` and
excludes this universal all-`D_c` saturator as the first transition from a lawful two-`c` raw
head to another multi-role pole. Rule-bearing and `D_b`-containing first saturators, singleton
targets, and later generalized product-residual carriers remain open.

Record [`MM-S33`](SALVAGE.md#mm-s33-leading-d_b-support-saturator-extinction) removes one
`D_b`-containing family. `DecimalSetterDepth.allCDeletion_peeledDoubleCHead_not_fiveAboveWidth`
proves the stronger fact that the all-`D_c` raw residual is not divisible by `5^(n+1)` for any
`n≥1`.
`DecimalSetterAncestry.leadingB_punctuatedUpper_code_perturbation` proves the exact marker
shift `P_b=P_c+μ10^(n+β+1)`, while `leadingBEraseLowerCode_eq_allEraseLowerCode` preserves the
literal lower word. At `n=entrySaturationWidth β`, the lower code contains the full gap and
`entryLeadingBErase_rawHead_shell_impossible` excludes the required depth-`n+β` shell. This
does not cover a nonleading `D_b`, a rule-bearing block, a singleton target, or a later
generalized carrier.

Record [`MM-S39`](SALVAGE.md#mm-s39-second-position-d_b-raw-head-extinction) first extends the
cut to every all-erasure block `D_cD_bD_c^t`. Record
[`MM-S40`](SALVAGE.md#mm-s40-first-beta-plus-one-position-d_b-extinction) subsumes that position.
`allCDeletion_regularRawHead_not_fiveAboveWidth` and
`allCDeletion_firstRawHead_not_fiveAboveWidth` separately prove that every all-`D_c` residual of
width `n` fails divisibility by `5^(n+1)`; the latter retains the exceptional-head three-way
exponent split. `aboveWidthUpperPerturbation_peeledDoubleCHead_shell_impossible` consumes this
stronger baseline. `tenPower_dvd_positionedB_punctuatedUpper_code_sub` factors an arbitrary
one-`D_b` change through its exact suffix of length `t+β+2`, while
`positionedBEraseLowerCode_eq_allEraseLowerCode` preserves the lower word. The composed theorem
`positionedBErase_rawHead_shell_impossible` excludes every prefix width `a≤β`, and
`gapFactor_dvd_positionedBEraseLowerCode_of_width_eq_entry` preserves full-gap support at the
entry width.

Record [`MM-S45`](SALVAGE.md#mm-s45-exceptional-late-one-d_b-boundary) closes all positions at a
regular raw head. `DecimalSetterDepth.allCDeletion_regularRawHead_not_fiveAtBeta` strengthens
the baseline to `5^β∤R_c`, and `betaDeepUpperPerturbation_regularRawHead_shell_impossible`
transfers that cut through any one-`D_b` upper perturbation.
`DecimalSetterAncestry.positionedBErase_regularRawHead_shell_impossible` consumes the exact
physical suffix factorization. Finally, `positionedBErase_shell_forces_exceptionalLate`
combines it with `MM-S40` and proves that every surviving shell has `prefixWidth>β` and the
exceptional terminal-run-`β−1` raw-head identity.

Record [`MM-S47`](SALVAGE.md#mm-s47-global-one-d_b-raw-head-extinction) kills that final tail.
`allCDeletion_firstRawHead_residueNormalForm` exposes the two exceptional-head coefficients
`C≡2` and `B≡1 (mod 5)`. The exact positioned perturbation has coefficient `D≡2`, while the
head and gap are also `2` modulo `5`. The theorem
`exceptionalRawHead_lateUpperPerturbation_shell_impossible` compares all three exact depths,
including both resonance arms and their corner. The physical specialization and
`positionedBErase_rawHead_shell_impossible_allPositions` exclude a sole `D_b` in every
all-erasure position.

Record [`MM-S49`](SALVAGE.md#mm-s49-nonempty-marker-all-erasure-extinction) absorbs arbitrary
marker superpositions into the unique rightmost `D_b`. For `w=u·b·c^t`,
`rightmostB_punctuatedUpper_code_sub_eq` factors the entire upper difference at depth
`t+β+2`, and `rightmostBUpperCoefficient_sub_two_dvd_five` proves its coefficient is always
`2` modulo `5`, independent of earlier markers in `u`. The identity
`|tagEncode_β(w)|=|w|+#_b(w)(β+1)` fixes the prospective pole at physical depth
`|tagEncode_β(w)|-1`; its divisibility descends to the three obstruction thresholds. The
theorem `letterErase_rawHead_shell_impossible_of_b_mem` combines the early, regular-head, and
exceptional-head cuts and excludes every all-erasure word with nonempty `D_b` support.

Record [`MM-S53`](SALVAGE.md#mm-s53-complete-all-erasure-first-entry-extinction) closes the
entire non-singleton all-erasure first-entry grammar. The remaining two-role pure-`D_c` case
has trace shell `(1,1)`, but `peeledNumerator_twoAdic_deepens` forces its raw residual strictly
deeper at two. `letterErase_rawHead_multi_shell_impossible` combines this boundary with
`MM-S19` for longer pure-`D_c` words and `MM-S49` for every word containing `D_b`. Hence every
surviving distinguished raw-head-to-multi block contains a rule tile.

Record [`MM-S54`](SALVAGE.md#mm-s54-rightmost-rule-phase-toggle-trichotomy) opens that remaining
rule grammar at its unique rightmost rule. Erasing every phase preserves the upper spelling,
while the lower-code difference factors as `10^s K`, where `s` is the erasure-tail width. The
coefficient is `550`, `480`, or `780` modulo `1000` according as zero, one, or at least two
roles precede the rule. Thus the outer cases have exact shells `(s+1,s+2)` and `(s+2,s+1)`;
the middle case has exact five-depth `s+1` and at least `s+3` factors of two. The raw residual
inherits these depths through `G(H−10μ)`. As a first extinction consequence,
`leadingRuleC_rawHead_multi_shell_impossible` excludes every `R_cD_c^s`, `s≥1`, first block.

Record [`MM-S56`](SALVAGE.md#mm-s56-exact-rule-resonance-grammar) assigns the all-`D_c`
comparison residual its exact five-depth. A regular raw head with final-seven width `h` has
depth `min(n,h+1)`; the exceptional head has depth `min(n,2β−1)`. Combining this frontier
with the rightmost-rule phase depth and the exact rightmost-`b` upper depth
`t_b+β+2` replaces every `b`-bearing spelling by a minimum-resonance equation. For pure
`c` words, a surviving rightmost rule is either in position two or has erasure-tail width
exactly `h` at a regular head and `2β−2` at the exceptional head. The arithmetic classifier
also collapses every regular `b`-bearing resonance to the same `s=h` arm; only three explicit
exceptional relative-position arms remain.

Record [`MM-S60`](SALVAGE.md#mm-s60-complete-b-bearing-rule-entry-extinction) closes every one
of those b-bearing arms by retaining normalized leading coefficients. At the exceptional head,
scaling by `45` gives base coefficient `2`, or `4` at `n=2β−1`, and coefficient `2` on both
the rightmost-`b` and phase perturbations; no minimum-depth subset cancels modulo five. At a
regular head, scaling by `81` gives coefficient `2^h` on both tied arms, whose sum remains a
unit, while the marker arm is deeper. The physical theorem
`bBearingRightmostRule_rawHead_shell_impossible` consumes the complete `MM-S56` position
grammar. The all-`c` position-two boundary and the exact later-frontier resonances remain.

Record [`MM-S62`](SALVAGE.md#mm-s62-all-c-position-two-rule-extinction) closes the position-two
boundary by combining its two-adic and five-adic profiles. With block width `n=t+2`, the phase
perturbation is divisible by `2^n` and has exact five-depth `n−1`. Before either raw-head
frontier, the all-erasure companion is also divisible by `2^n`; beyond it, the companion has
strictly shallower exact five-depth. The physical equal-depth shell is impossible in both
regimes. Composing this obstruction with `MM-S56` leaves only the later all-`c` tail widths `h`
and `2β−2`.

Record [`MM-S65`](SALVAGE.md#mm-s65-complete-all-c-rule-entry-extinction) closes both later
frontiers. At a regular head, the `81`-scaled all-erasure and phase arms have equal normalized
residue `2^h`; their sum remains a five-adic unit at depth `h+1`, below the physical target. At
the exceptional head, the `45`-scaled base coefficient is `2` or `4` and the phase coefficient
is `2`; their sum is `4` or `6` modulo five at depth `2β`, again below the target. Thus every
all-`c` rightmost-rule first entry is impossible. Generalized carriers and singleton targets
remain separate.

Record [`MM-S66`](SALVAGE.md#mm-s66-complete-rule-bearing-first-entry-extinction) performs the
exhaustive two-letter split. A rightmost-rule word containing `b` is impossible by `MM-S60`;
one without `b` consists entirely of `c` and is impossible by `MM-S65`. Consequently no
rule-bearing block carries the distinguished two-`c` raw head into a multi-role pole.

Record [`MM-S67`](SALVAGE.md#mm-s67-complete-distinguished-first-entry-extinction) performs the
exhaustive phase split on an arbitrary physical role block. A word with no rule is exactly the
letterwise all-erasure block and dies by `MM-S53`. Otherwise it factors at its unique rightmost
rule, with only erasures afterward, and dies by `MM-S66`. Thus no non-singleton first block
carries the distinguished two-`c` raw head into another multi-role pole.

Record [`MM-S74`](SALVAGE.md#mm-s74-triple-free-bridge-frontier) completes the outer algebraic
mortality normal form. `bridgeScalar_append_delimiter_cube` factors a bridge coefficient at any
`S³`; recursive descent extracts a contiguous cube-free zero chunk from every zero matrix word.
`CoreSpelling` parses its boundary-trimmed core into `S²`-separated blocks and proves the exact
three-coordinate execution. `CoreSpelling.zero_frontier` excludes a lone root block and leaves
exactly a singleton erasure target, a non-singleton target over one root block, or a
non-singleton target over a deeper history. `isMortal_iff_exists_parsedZeroFrontier` is the full
converse equivalence, and `mortalityProblem_mortal_iff_exists_parsedZeroFrontier` transports it to
the cleared integer family. The remaining theorem must identify or exclude the arbitrary
square-reset source; `MM-S67` covers only its distinguished two-`c` raw-head specialization.

Record [`MM-S77`](SALVAGE.md#mm-s77-shallow-generalized-raw-head-adapter) computes the exact
one-root square reset. With `H` the full punctuated source upper code and
`Δ=μ·10^|upper|−H`, a shallow pole is equivalent to
`gap(10^β)·P·H=lift(10^β)·V·Δ`. A parser-lawful rule-ended source makes `H` a decimal-seven unit
and `Δ` a decimal-three unit. This supplies the physical equation and both root shells without
identifying the full root with `MM-S67`'s peeled two-`c` head.

Record [`MM-S79`](SALVAGE.md#mm-s79-minimum-body-lawful-shallow-pole) shows that the generalized
equation cannot be excluded indiscriminately. At `|body|=β−1`, the target
`R_c::body.map D` has literally equal punctuated upper and lower words, while the source `[R_c]`
has `9H=lift` and `9Δ=gap`. It therefore occupies the exact shallow `MM-S74` frontier. The tag
source already halts and this target is its unique terminal spelling, so the pole is lawful.
Compiler-emitted bodies have length `(safetyBound·β+1)(β−1)>β−1` and remain outside this slice.

Record [`MM-S81`](SALVAGE.md#mm-s81-one-r_c-root-terminal-normalization) removes the minimum-body
restriction from the root normalization. For every body and target,
`HitsSquarePole target [[R_c]]` is equivalent first to equality of its boundary codes and then,
by radix-ten code injectivity, to the literal Neary terminal equation. Hence the complete
one-`R_c` shallow-root pole language is lawful; malformed shallow roots must have another
rule-ended spelling.

Record [`MM-S82`](SALVAGE.md#mm-s82-one-r_b-root-sign-extinction) closes the other one-role root.
Its exact complement satisfies `9Δ=−lift`; the generalized pole's left side is strictly positive
and its right side nonpositive for every target. Together S81 and S82 prove that a one-role
source hits exactly when it is `R_c` and the target is a literal terminal match. Every unresolved
shallow root now has length at least two.

Record [`MM-S83`](SALVAGE.md#mm-s83-leading-b-shallow-root-sign-extinction) extends the sign wall
to arbitrary source length. Any root beginning with a `b`-role has complement
`−(5·10^(β+1+n)+code(tail)·10^(β+1)+μ)`, hence cannot satisfy the shallow pole equation. Every
unresolved malformed shallow source now begins with `c` and has length at least two; the
length-two residue consists only of `cb` and `cc`.

Record [`MM-S84`](SALVAGE.md#mm-s84-complete-shallow-root-terminal-normalization) closes that
entire residue and every longer parser-lawful shallow root at once. A non-singleton
erasure-ended target has upper and lower codes `77 (mod 100)`, so its calibrated trace has shell
`(1,1)`. Rewriting the pole as `H·trace=lift·μ·10^m·V` forces the source upper length `m=1`.
Parser law then makes the source exactly `R_c`, and S81 makes the pole equivalent to literal
terminal equality. No malformed shallow pole remains.

Record [`MM-S85`](SALVAGE.md#mm-s85-parser-ray-singleton-adapter) constructs the exact
homogeneous quotient of the physical `bridgeState` and proves its block action is the recursive
peeled-carrier J-fraction step. `hitsSquarePole_singleton_iff_rayEquation` gives the
arbitrary-history singleton criterion, while
`hitsSquarePole_singleton_cons_iff_peeledEquation` transports it bidirectionally to the exact
`peeledNumerator` equation under a nonzero projective representation. The shallow singleton
branch is unconditionally empty. For a deeper parser history admitting decimal-unit peeled
coordinates, `singletonPole_of_unitPeeledCarrier_currentShape` excludes a singleton current
block and forces every erasure-ended current block to be non-singleton with at least `β+3` upper
digits. Existence of those unit coordinates for every relevant minimal parser tail, followed by
integral denominator ancestry, is the remaining adapter obligation.

Record [`MM-S86`](SALVAGE.md#mm-s86-two-block-singleton-source-classifier) closes that ancestry
obligation for a one-root older history. `admitsUnitPeeledCarrier_iff_ratio_hasDecimalShell`
identifies unit peeled ancestry with quotient shell `(1,1)`, and
`rootRay_admitsUnitPeeledCarrier_iff_upperLength_eq_one` computes a root quotient's shell as
`(m,m)`. The uncancelled ray recurrence proves that a multi-role current block under a singleton
target forces `m=1`; parser law makes the root exactly `R_c`, after which S85 gives the long
bound `upperLength(current)≥β+3`. A separate three-case valuation proof excludes every singleton
current over every root. `singletonPole_twoBlockSource_classifier` packages the complete
parser-lawful result. The fixed-root long multi-role code equation is the sole survivor at two
source blocks.

Record [`MM-S88`](SALVAGE.md#mm-s88-r_c-root-singleton-d_c-extinction) closes the `D_c` half of
that fixed-root survivor. `singletonCTrace_eq` and the exact `R_c` calibrations reduce the pole
equation to `2·10^β(P−V)=7μ·10^m`. Since `m≥β+3`, decimal suffix exhaustion factors the
difference at depth `m−β−1` and forces a lawful prefix of length `2β+2` to have code `35μ`.
The universal leading-digit lower bound contradicts the marker upper bound when `β≥3`.
`singletonC_twoBlockSource_impossible` packages the unconditional parser-lawful extinction. The
two-block singleton frontier now consists only of target `D_b` over `R_c`.

Record [`MM-S89`](SALVAGE.md#mm-s89-complete-two-block-singleton-extinction) closes that final
arm. `hitsSquarePole_singleton_ruleCRoot_iff_traceDiscrepancy` factors every singleton target
over `R_c` through the same current code discrepancy. The `D_b` trace has coefficient
`B=5200ρ²−18398ρ+2443`; shell balance and suffix exhaustion reduce its pole equation to
`BK=35μ·lift`, where `K` is a lawful prefix of length `2β+2`. Uniform lower bounds on `B,K`
and upper bounds on `μ,lift` contradict this equality. The combined
`singletonTarget_twoBlockSource_impossible` theorem removes every target letter. Any remaining
singleton pole has at least three source blocks.

Record [`MM-S90`](SALVAGE.md#mm-s90-exact-singleton-tail-ancestry-equivalence) settles the unit
ancestry question on every actual singleton pole. `parsedRay_ne_zero_of_blocksLaw` supplies the
nondegenerate older quotient. Solving the recurrence backward and comparing the `(1,1)` current
trace with the deeper pole correction proves that a long multi-role current automatically gives
an older quotient of shell `(1,1)`. The existing forward wall gives the converse. Lean packages
the exact equivalence between unit peeled ancestry and the current shape
`length≥2, upperLength≥β+3`. The physical upper-length identity then sharpens the complement
to singleton currents or all-`c` multi-role currents of width `2..β+2`; every `b`-bearing
multi-role current lies automatically in the unit branch. The integral and primitive-gap
normalization of that long branch is resolved separately by `MM-S91`.

Record [`MM-S91`](SALVAGE.md#mm-s91-exact-parser-gap-clean-ancestry-gate) settles the integral
normalization and identifies the remaining coprimality seam exactly. Any parser quotient of
shell `(1,1)` has integral decimal-unit coordinates with `D=E·Nprev`; on a concrete parser step
they are a nonzero common scaling of the physical residual and inherited upper coordinate.
Gap-clean coordinates exist if and only if the primitive gap divides the reduced numerator of
the quotient after removing its built-in factor ten. The uniform lawful tail
`[R_c,D_c] ; [R_c,R_c]` violates this condition for every `β≥3` and every tag body: its quotient
has shell `(1,1)`, while the primitive gap is coprime to its reduced numerator. Shell and parser
law alone therefore cannot feed the gap-clean quotient theorem.

Record [`MM-S94`](SALVAGE.md#mm-s94-three-block-singleton-chamber-classification) resolves the
first complete three-source shell layer. Every lawful singleton pole has positive older
quotient. With multi-role current and intervening blocks, a deep root forces the intervening
block to be exactly two `c` roles and the current into the long corridor. A shallow root is
exactly `R_c`; there the long corridor is equivalent to one exact discrepancy shell, while its
complement is an all-`c` current of width at most `β+2`. Exact suffix exhaustion reduces the
long intervening head to `cb` or `cc`. Both singleton currents are impossible over `R_c`, for
every intervening block and either singleton target. Deep-root singleton-current histories and
the surviving multi/multi grammar remain open.

Record [`MM-S95`](SALVAGE.md#mm-s95-complete-three-block-singleton-current-extinction) closes
the remaining singleton-current quadrants. Every physical root quotient is below two, and one
singleton step preserves that strict chamber; an actual singleton pole with singleton current
requires the older quotient above two. This kills consecutive singletons. Exact coordinate
shells kill a singleton current above a multi-role intervening block and deep root, while the
shallow root reduces to the `R_c` extinction in `MM-S94`. Thus every lawful three-block
singleton pole has a multi-role current. When the intervening block is also multi-role, the
complete `MM-S94` classifier applies with no separate current-shape premise.

Record [`MM-S96`](SALVAGE.md#mm-s96-contaminated-tail-factorwise-pole-gate) replaces the failed
gap-clean cancellation on the uniform counterfamily by an exact support law. Any singleton pole
over that tail forces the primitive gap to divide the product of the current and inherited lower
codes. Consequently every divisor of the gap that is coprime to the inherited code divides the
current code, with a primewise absence-to-entry corollary. The coprimality boundary is real:
Lean checks an explicit `β=3` body whose inherited lower code contains the whole gap. This body
is not a pole witness.

Record [`MM-S97`](SALVAGE.md#mm-s97-short-all-c-three-block-shell-grammar) fixes the complete
mixed-prime discrepancy grammar for all-`c` currents through width `β+2`. Widths at most `β`
have shell `(k+β+1−n,k+β−n)`; width `β+1` has `(k,k−1)`. At width `β+2`, the five-depth is
always `k−1`, and target `D_c` has the full reversed shell `(k−2,k−1)`. The unique unresolved
short seam is target `D_b` at width `β+2`: its coefficient has a checked factor
`2^(β+4)`, but the remaining phase-sensitive two-adic residual is not yet classified.

Record [`MM-S98`](SALVAGE.md#mm-s98-long-r_c-gap-clean-ancestry-extinction) removes the clean
branch from every long `R_c` survivor, not merely the uniform counterfamily. Exact suffix
exhaustion writes its discrepancy as `H·10^(k−1)`, so the normalized older quotient is exactly
`μ/H`. Its reduced numerator divides the marker and is therefore coprime to the primitive gap.
The exact criterion in `MM-S91` then forbids every gap-clean integral descended carrier. The
pole itself remains hypothetical; all further attacks on this arm must retain factorwise gap
support.

Record [`MM-S100`](SALVAGE.md#mm-s100-complete-three-block-singleton-next-extinction) closes the
last cardinality seam in the three-block source. A `D_b` intervening singleton contradicts the
strict quotient-one wall. A `D_c` intervener forces a short all-`c` current whose exact
two/five-depth balance fails for both shallow and deep roots. Hence every lawful three-block
singleton pole has both non-root blocks multi-role. The canonical classifier is now
unconditional and exposes only the known multi/multi deep-root or `R_c` chambers.

Record [`MM-S101`](SALVAGE.md#mm-s101-long-r_c-peeled-head-support-gate) supplies the required
factorwise replacement on the full long-head family. Every hypothetical pole forces
`q∣V_current(H−10μ)`. For the `cb` head, `H−10μ=−q` exactly, so the first-pole support gate is
completely saturated. For a `cc` head with fringe code `F`, the same coefficient is congruent,
up to the unit eighteen, to `18F−35`; hence `q∣V_current(18F−35)`, and every gap divisor absent
from that fringe residue enters the current lower code.

Record [`MM-S102`](SALVAGE.md#mm-s102-long-double-c-relative-gap-resonance) resolves the lawful
`cc` fringe coefficient into one smaller primitive gap. A decimal-unit head supplies
`1≤s≤β−1` with `9(H−10μ)=q_s−10q_β`, so every hypothetical pole forces
`q_β∣V_current q_s`. Common factors of `q_β` and `q_s` are exactly the factors of `q_s` that
divide `10^(β−s)−1`. Every ambient prime absent from the current lower spelling is therefore an
explicit relative-position decimal-period resonance, rather than an arbitrary fringe factor.

Record [`MM-S103`](SALVAGE.md#mm-s103-long-terminal-head-collapse-extinction) kills the
support-saturated `cb` chamber without coprimality. The terminal head satisfies both `9H=G` and
`H−10μ=−q`; with `E=9q`, the exact three-block equation factors by nonzero `Gq` and becomes
`S(P−V)=7μGA`. This is precisely the `R_c`-rooted two-block singleton equation excluded by
`MM-S89`. Hence every long `cb` three-block pole is impossible, for either singleton target.

Record [`MM-S37`](SALVAGE.md#mm-s37-decimal-three-shape-frontier-extinction) separates the
ternary and decimal first-multi-transfer fronts. The single theorem
`DecimalSetterDepth.firstMultiTransfer_threeShapeFrontier_impossible` consumes the three role
shapes left by the swapped ternary gate. `peeledMultiPole_length_ne_two` kills the two-`c`
multi-to-multi case. `peeledMultiToSingleton_beta_add_three_le` kills the `(β+1)`-`c`
multi-to-singleton case. `peeledSingletonToSingleton_impossible` kills the `D_b`-to-singleton
case without its preceding two-`c` hypothesis. The theorem does not assert that the ternary
trichotomy classifies decimal orbits; longer generalized decimal carriers remain open.

Record [`MM-O29`](SALVAGE.md#mm-o29-uniform-empty-front-local-rays) proves that the finite
empty-front survivor is not a width-three accident. For every `β≥3` and every length-`β` tag
word, Lean constructs the exact body-independent projective pullback through `D_b;D_c;D_c`.
The displayed scale depths are `β+1,1,0`; primitive reduction cancels only three-adic units. The
initial predecessor cylinder is a multiple of
`3^(2β)`, and the intermediate gap has depth `β+t+2` when the target ends in `b c^t`, or
`2β+1` for the all-`c` target. This is a local backward-ray theorem only: it asserts neither
forward reachability from the encoded entry nor a pole. Computational width-six diagnostics
reject universal one-step maximum-coordinate and Farey-height monotonicity; a history-sensitive
multicone or multi-step weight remains possible.

Record [`MM-S104`](SALVAGE.md#mm-s104-exact-deletion-c-contraction-chamber) formalizes the observed
Farey failure. For a primitive carrier `0<d<n`, the sign-normalized inverse-`D_c` adjugate is
`(Hr(n−d), 2(rn+Hd))`. Lean proves that its gcd is `3H` exactly when
`H/2∣n`, `gcd(r,d)=1`, and `gcd(n−d,3μ)=3`; in that channel, normalized Farey height contracts
exactly when `r(n−d)<3n`. The normalized denominator ratio is
`2μ/H−2(n−d)/(3n)`, whose limiting factor is strictly below `4/5`. The adapter theorem advances
the signed raw pair through the existing singleton-`D_c` carrier recurrence with determinant
`−6HRμ`. No theorem yet classifies which earlier physical blocks enter this chamber.

Record [`MM-S87`](SALVAGE.md#mm-s87-empty-front-backward-chamber-cut) supplies the first global
ancestry cut. Every physical `MM-O29` empty-front seed satisfies `X>H`. Above that ray, an inverse
physical block has the exact form `(P−cA)/V` with `0<c<3`. Lean exhausts the relative upper and
lower spelling lengths and proves that no block whose first role letter is `b` can land in
`(1,r/(r−3))`; every `MM-S104` slope-chamber ancestor is therefore `c`-leading. For the literal
`(R_c,D_b)` block against body `b c^(β−2)`, the exact codes imply
`(x−1)/x<1/(80ρ)` whenever `x>1`. The theorem does not force an arbitrary chamber ancestor to
equal that block; this remaining step must consume the `MM-S104` gcd channel.

Record [`MM-S105`](SALVAGE.md#mm-s105-conditional-post-rcdb-no-reentry) closes the successor of
that literal branch. Physical empty-front seeds satisfy `c>8ρ²`. After the canonical
`(R_c,D_b);D_c` pullback, the boundary intercept `Ξ` lies above `6·3^(β−6)/5` and below one of
two fixed-point margins. The exact next-block numerator automaton is
`b:X↦9ρX+H`, `c:X↦3X−r`. Every `c`-leading block is negative; exact ternary length and prefix
bounds put every `b`-leading block below one or above `51/50` at width six and `6/5` thereafter.
Hence no next physical block re-enters `(1,r/(r−3))`. This is conditional on the literal
canonical history. Exact-block forcing is false: the width-six target `c^6`, body `bcbcc`, and
block `(R_c,D_b,D_b)` survive the full `3H` contraction channel, and longer modular-return
survivors remain outside the theorem.

Record [`MM-S106`](SALVAGE.md#mm-s106-primitive-physical-pullback-cancellation) restores the
arithmetic erased by immediate primitive normalization. For a positive raw pullback, Lean splits
the gcd of `h·s` with its denominator into the residual gcd and the remaining half-head gcd. It
proves that the full factor `h` survives in the primitive numerator exactly when that remaining
denominator is coprime to `h`. Before cancellation, the physical raw numerator is congruent to
`Prn` modulo `h`; since `gcd(h,r)=1`, raw divisibility is exactly
`h/gcd(h,n) ∣ P`. The theorem assumes natural coordinates and a genuine subtraction. It neither
classifies physical blocks nor connects an `MM-O29` seed to the encoded entry or a pole.

Record [`MM-S92`](SALVAGE.md#mm-s92-primitive-empty-front-seed-adapter) instantiates that seam on
the public `MM-O29` seed cores. Writing `U` for the natural target code and `B,C>0` for the two
polynomial cores, Lean proves that the seed is the primitive ratio obtained from
`(2HB+C,2B)` after cancelling `g₀=gcd(C,2B)`. If `h=H/2` and
`d=gcd(h,2(U−4))`, then `gcd(h,g₀)=d` and `gcd(h,N)∣d` for the primitive numerator `N`.
Consequently any raw half-head pullback forces `h/d∣P`; the exact raw and post-cancellation
equivalences remain available with all coordinates expanded in `U`. The bound is sharp as a
support statement but does not imply `gcd(h,N)=1`, and no physical block classification follows.

Record [`MM-O30`](SALVAGE.md#mm-o30-primitive-normalization-collapse) closes the tempting blanket
two-step Farey argument. At width six, Lean checks an explicit seed above `H`, its exact canonical
`(R_c,D_b)` primitive pullback, and the following singleton `D_c` pullback in the full `3H`
channel. Farey height decreases on the first step, the second step, and the complete window. The
seed is an abstract local carrier: the theorem proves neither that it belongs to the `MM-O29`
family or encoded-entry orbit nor that it is a pole. A valid Lyapunov theorem must therefore use
the target-code restrictions from `MM-S92` or stronger ancestry data.

Record [`MM-S93`](SALVAGE.md#mm-s93-universal-contraction-chamber-entry-gap) removes the literal
block restriction from the Archimedean side of the chamber ancestry. For every compiler body of
length at least `β−1` beginning in `b`, every nonempty physical block pulling any carrier above
`H` into `(1,r/(r−3))` has equal upper/lower spelling lengths and relative gap
`(x−1)/x<1/(80ρ)`. Lean then identifies the exact post-`D_c` boundary intercept and bounds it by
`0<Ξ<8·3^(β−6)/5`. This is a local entry theorem, not reachability, a primitive-channel
classification, post-contraction no-reentry, or a pole. The remaining successor cut needs a
quotient-scale lower bound from `MM-S104` normalization or `MM-S92` target ancestry.

Record [`MM-S99`](SALVAGE.md#mm-s99-sharp-post-contraction-successor-frontier) replaces that
lower-bound route. The common swapped prefix has exact code `45ρ−5`, strengthening the physical
entry bound to `(x−1)/x<1/(90ρ−10)`. Its post-`D_c` intercept lies below the precise affine
ceiling used by the `MM-S105` automaton. Lean composes one arbitrary further physical block: every
`c`-leading successor is negative, and every `b`-leading successor is below one except when its
lower spelling is shorter than `Q` times its upper scale. Width six retains one additional
critical rule-`b` prefix. No primitive-channel, reachability, or pole conclusion is asserted.
Record [`MM-S21`](SALVAGE.md#mm-s21-bounded-decimal-suffix-cycles) closes the fixed-precision
suffix-descent lane. `DecimalSetterSuffix.cycleDefect_lift` gives an explicit one-digit lift for
the stationary carrier defect `10^hEx²−τx+μGV`, whose derivative is `−1` modulo ten.
`cycleDefect_roots_congruent` proves that each precision has one residue root.
`exists_cycleDefect_root` constructs the resulting coherent address through every power of ten,
and
`peeledNumerator_factor` restores the literal generalized residual consumed by the recursive
carrier. `emittedBlock_exists_approximate_cycle` then composes them in the exact normalized
recurrence. For each emitted multi-role block and every `k`, it produces an exact factorization
whose next carrier ratio equals the current ratio modulo `10^k`. The theorem asserts bounded
residue self-loops only; it proves neither an exact rational cycle nor reachability from the
distinguished entry.

Record [`MM-O20`](SALVAGE.md#mm-o20-decimal-first-cylinder-collision) formalizes the first
unbounded suffix interface and its failure of physical decoding. `inverseCarrier_sub_hasDecimalShell`
proves exact one-step contraction; `BackwardBlock.pullbackWord_sub_hasDecimalShell` sums the
depth gains over an arbitrary backward word. `inverseCarrier_mem_carrierCylinder` and
`existsUnique_inverseCarrier_unit_iff_carrierCylinder` identify the local image, with its unique
tail, with one exact joint `2`/`5` cylinder.
`physicalCarrierCenter_sameUpper_sub_hasDecimalShell` reduces center separation to a lower-code
discrepancy. Finally, `emittedHiddenBlocks_firstCylinder_collision` proves that the lawful blocks
`R_bR_cD_b` and `D_bR_cD_b` have the same first cylinder under the actual decimal calibration
and compiler body bounds. This kills first-cylinder itinerary decoding but does not identify
their complete inverse branches.

Record [`MM-S36`](SALVAGE.md#mm-s36-complete-hidden-branch-separation) resolves that complete-
branch boundary. `DecimalSetterSuffix.forwardCarrier_inverseCarrier` provides the exact forward
decoder, while `inverseCarrier_sub_hasDecimalShell` and
`BackwardBlock.pullbackWord_sub_hasDecimalShell` now preserve arbitrary, not merely equal,
`2`/`5` depth pairs. `DecimalSetterBranchSeparation.hiddenInverseBranches_sub_hasDecimalShell`
proves that the collision pair differs by the exact shell `(ℓ+4,ℓ+5)` at a common tail, and the
outer-word theorem shifts both depths without erasing the gap. Finally,
`emittedHiddenInverseBranches_pullbackWord_eq_forces_tail_sub_hasDecimalShell` strips a common
outer word by injectivity and proves that any cross-tail collision requires shell
`(ℓ−2β+1,ℓ−2β+2)` between the later tails. This classifies the synchronization debt but does
not yet exclude it from the encoded-entry orbit.

The dimension-two affine ledger has the following checked records:

| Record | Formalization obligation |
| --- | --- |
| [`D2-S02`](SALVAGE.md#d2-s02-monotone-affine-path-form) | affine conjugacy, elementary case split, operational word normal form, and recovery of block lengths |
| [`D2-S03`](SALVAGE.md#d2-s03-two-place-shell-walls) | exact `2`/`3` multiplier valuations, negative and positive wall branches, finite simultaneous-unit wait interval, and wait-independent simultaneous-debt sum |
| [`D2-S04`](SALVAGE.md#d2-s04-real-trap-ternary-predecessor-nucleus) | computable maximal predecessor wait, sharp three-wait real-trap window, and exact fixed-source one-step reduction |
| [`D2-S05`](SALVAGE.md#d2-s05-fixed-source-real-trap-rays) | exact source trisection, normalized mantissa rays, target-depth offsets, and one-candidate fixed-source membership |
| [`D2-S06`](SALVAGE.md#d2-s06-spectator-prime-denominator-skeleton) | preservation of every prime-to-30 denominator exponent through arbitrary shell schedules and first exits |
| [`D2-S07`](SALVAGE.md#d2-s07-period-ten-shell-guard) | exact period-ten acceptance, the tail-dependent period `2·5^(ℓ+1)`, finite residue reduction, sharpness by unit zero preimages, and failure of every fixed wait modulus |
| [`D2-S08`](SALVAGE.md#d2-s08-twelve-class-target-depth-collapse) | exact target/wait shift conjugacy, equality of every deep nonempty predecessor set, depth-periodic unitality, and guarded reduction to twelve canonical target-depth classes |
| [`D2-S09`](SALVAGE.md#d2-s09-centered-lower-mantissa-recurrence) | complete three-branch reverse address, centered lower numerator, exact gcd cancellation and valuation transition, isolation of the sole secondary wall, and an infinite guarded fixed family with unbounded centered cancellation |
| [`D2-S10`](SALVAGE.md#d2-s10-finite-secondary-wall-nucleus) | exact wall cancellation, computable return depth, bounded three-power denominator loss, target-dependent finite successor rectangle, functional transition, eventual periodicity, fixed-component recognition, and twelve-class depth product |
| [`D2-S11`](SALVAGE.md#d2-s11-absorbing-four-divisible-cone) | exact upper and middle normalized coordinates, exact two-adic updates in the four-divisible stratum, branchwise denominator absorption, and the lower-wall three-stratum exit classifier |
| [`D2-S12`](SALVAGE.md#d2-s12-exact-wall-odd-two-cycle-family) | sharp admissible depth range, reduced wall and odd coordinates, exact guarded two-step return, uniqueness at fixed depth pair, strict infinitude, and accumulation at the wall boundary `9/10` |
| [`D2-S13`](SALVAGE.md#d2-s13-guarded-upper-run-cycles-of-every-period) | the full `L_n,U₀^r,U₁,M_m` family, exact interval and branch identities, complete prefix guards, two-adic phase strata, phase separation, and primitive guarded cycles of every period at least three |
| [`D2-S14`](SALVAGE.md#d2-s14-arbitrary-body-wall-excursion-saturation) | periodic-point real-trap localization, arbitrary-body wall anchoring, exact two-/five-adic guards, factor universality, and the finite forbidden-factor no-go |
| [`D2-S15`](SALVAGE.md#d2-s15-fixed-endpoint-centralizer-reduction) | two-adic slope value, exact length/sum slope classification, fixed-point uniqueness, periodic-point equality iff global commutation, and the equal-/unequal-slope fibre split |
| [`D2-S16`](SALVAGE.md#d2-s16-periodic-centralizer-determinant-fork) | schedule-power periodicity, guarded bipowers, the dependent-vector global power relation, and the independent-vector injective `ℕ²` loop family |
| [`D2-S17`](SALVAGE.md#d2-s17-fixed-endpoint-fibre-dichotomy) | equal-grade point-collision rigidity and the exact balanced-kernel/unequal-slope collision-source decomposition of every fixed endpoint fibre pair |
| [`D2-S18`](SALVAGE.md#d2-s18-same-length-cross-grade-five-carry) | parity/LTE valuation of every shell-ratio and equal-length slope gap, plus the exact five-unit collision-source criterion for unequal total waits |
| [`D2-S19`](SALVAGE.md#d2-s19-same-length-collision-acceptance-certificate) | the exact affine-determinant valuation criterion for a five-unit common target and, equivalently, every prefix guard on both sides of a same-length cross-grade collision |
| [`D2-S20`](SALVAGE.md#d2-s20-positive-endpoint-suffix-antichain) | the cleared fixed-source equation, gain and offset antitonicity in reverse cumulative waits, strict positive-source endpoint order, and the two-sided suffix-crossing condition for every collision |
| [`D2-S21`](SALVAGE.md#d2-s21-affine-determinant-carry-stripping) | the exact cleared affine determinant identity, corrected positive acceptance exponent, paired initial and terminal recurrences, and common-end endpoint stripping |
| [`D2-S22`](SALVAGE.md#d2-s22-prefix-carry-minimum-classifier) | the exact weighted suffix balance and real-trap corridor, complementary prefix-determinant expansion, termwise parity/LTE values, unique-minimum obstruction, bounded cancellation partner, generic even-gap successor, and sharp accepted/rejected witnesses |
| [`D2-S23`](SALVAGE.md#d2-s23-length-two-mixed-sign-classifier) | the complete positive-source length-two normal form up to swap, exact source and target coordinates, full tail- and gap-shift valuation laws, `k≤2` real bound, two exact gap-residue families, exhaustive forty-pair target tables, exact real-gauge classification, and the final semilinear acceptance iff |
| [`D2-S24`](SALVAGE.md#d2-s24-first-length-three-chamber-cut) | the exact source and target throughout the closed positive-positive-negative length-three chamber, terminal-gauge independence of the source, the uniform real-trap reduction to `k∈{1,2}`, global prefix-guard implication of source acceptance, the universal depth-two terminal carry, exact ten-periodic terminal acceptance, the finite outer parameter cut, and forced even first displacement |
| [`D2-S25`](SALVAGE.md#d2-s25-remaining-strict-length-three-chamber-classifier) | the exhaustive four-chamber arithmetic partition, real exclusion of the positive-negative-negative chamber, exact Archimedean and five-adic reductions of both alternating chambers, exact carry periods, three forty-pair target tables, backward propagation of all prefix guards, and the final semilinear acceptance iff statements |
| [`D2-S26`](SALVAGE.md#d2-s26-centered-length-three-residual-depth-match) | exact centered quotient and cleared-numerator identities in both nonunit-denominator parity branches, depth-two carry iff numerator-depth classifiers, exact fixed-wall difference laws, coefficient depth forced from target acceptance, and the fixed-residual/moving-wall depth match |
| [`D2-D05`](SALVAGE.md#d2-d05-prescribed-translation-count) | primitive linear-polynomial divisibility, bounded carries in both scan directions, ordered-marker automaton, regular control, and `a=±1` cases |
| [`D2-D06`](SALVAGE.md#d2-d06-private-prime-peeling) | unique-minimum valuation calculation, zero endpoints, fixed-count reduction, reversed language, and positive private valuation |
| [`D2-D07`](SALVAGE.md#d2-d07-bounded-valuation-orthants) | localization support, denominator bounds in both orthants, invariant-interval recognition, finite graph, and regular-control product |
| [`D2-D10`](SALVAGE.md#d2-d10-real-trap-exterior) | invariant real trap, extremal zero-wait envelopes on both exterior components, explicit computable schedule-length bounds, and fixed-count reduction |
| [`D2-M01`](SALVAGE.md#d2-m01-benchmark-critical-shell) | benchmark conjugacies, endpoint-shell translation, guarded `5`-adic transition, parity guard, and no-return-after-exit theorem |
| [`D2-O02`](SALVAGE.md#d2-o02-critical-shell-periodic-saturation) | complete: rational periodic cycles for every nonempty finite wait schedule, raw/shell conjugacy, contextual boundary factorization, an infinite odd-length raw kernel family with guarded contextual cycles, exact persistence under unit normalization, a two-seed cancellative pump, and three independent length-30 relations; audited strengthening: terminating but nonconfluent critical-pair census, bounded five-rule kernel completeness through length 30 and six unexplained classes at 31 after adjoining the family member, infinite completion, finite-precision completeness, rational aperiodic addresses, density, and period-one single-wait transition rigidity |
| [`D2-O03`](SALVAGE.md#d2-o03-fixed-source-adjacent-saturation) | accepted fixed-source adjacent collision family, target injectivity, complementary target pole, and sole-candidate ray membership |
| [`D2-O04`](SALVAGE.md#d2-o04-forced-exit-surface) | exact forced-exit valuation, post-exit valuation descent and target-derived tail length, two-adic surface coordinates, injectivity, two-candidate surface membership, and fixed-count regular-control reduction of the full continuation cone |
| [`D2-O07`](SALVAGE.md#d2-o07-universal-exit-suffix-collapse) | exhaustive valuation classification of every critical-shell exit and the two-candidate fixed-target length reduction for every nonempty suffix |
| [`D2-O08`](SALVAGE.md#d2-o08-real-trap-backward-saturation) | exact rational predecessor cover of the half-open real trap, preservation of `5`-adic units in reverse, and guarded predecessor schedules of every prescribed block length |
| [`D2-O09`](SALVAGE.md#d2-o09-guarded-real-pole-reset) | exact normalized band coordinates, full deepest-branch depth reset, an unbounded period-fifty reset family preserving the real and `5`-adic guards, its fixed-source feeder, two-/three-adic profile, and target injectivity |

The shell record does not decide the benchmark. Every fixed exit has a decidable suffix and every
real-exterior target has a computable length bound, but an arbitrary critical prefix inside
`[1/5,1/2]` can produce infinitely many exits. A formal benchmark theorem must represent that
union effectively rather than hide it behind pointwise decidability. The audit is
[`audits/dimension-two-affine-peeling-2026-07-25.md`](audits/dimension-two-affine-peeling-2026-07-25.md);
the periodic saturation theorem and its remaining arithmetic boundary are reconstructed in
[`audits/m32-gpi2-residue-blindness-2026-08-30.md`](audits/m32-gpi2-residue-blindness-2026-08-30.md);
formalization and the shell attack are tracked in
[#7](https://github.com/forever-and-ever/math/issues/7).

The `M₅(3)` delimiter attack has the following foundational records:

| Record | Formalization obligation |
| --- | --- |
| [`MM-O06`](SALVAGE.md#mm-o06-pure-power-punctuation-obstruction) | common image and kernel of the lifted paired data, fixed-vector extraction, and contradiction with a contextual pure-power separator |
| [`MM-O07`](SALVAGE.md#mm-o07-setter-parameter-rigidity) | boundary alignment forces `r=t/μ`; verify the rejected benchmark coefficient |
| [`MM-M03`](SALVAGE.md#mm-m03-five-state-setter-punctuation) | explicit setter matrices, delimiter powers and ranks, regular decoder, and `S²A_cS³=λC̃L̃` |
| [`MM-M06`](SALVAGE.md#mm-m06-formal-decimal-setter-compiler) | formal decimal matrices, exact rank profile and regular decoder, forward integer compiler, and arbitrary `S³` scalar-bridge fracture |
| [`MM-S74`](SALVAGE.md#mm-s74-triple-free-bridge-frontier) | recursive delimiter-cube coefficient factorization, exhaustive cube-free block parser, exact execution, and mortality-equivalent singleton/shallow/deep pole frontier |
| [`MM-S77`](SALVAGE.md#mm-s77-shallow-generalized-raw-head-adapter) | exact shallow square-reset equation, decimal coefficient calibration, and full-root code/complement unit shells |
| [`MM-S79`](SALVAGE.md#mm-s79-minimum-body-lawful-shallow-pole) | literal minimum-body target identity, exact shallow frontier witness, immediate source halting, unique terminal spelling, and compiler-length separation |
| [`MM-S81`](SALVAGE.md#mm-s81-one-r_c-root-terminal-normalization) | exact equivalence between the one-`R_c` shallow pole language and literal Neary terminal matches |
| [`MM-S82`](SALVAGE.md#mm-s82-one-r_b-root-sign-extinction) | exact negative complement of the one-`R_b` root and complete one-role shallow-source classification |
| [`MM-S83`](SALVAGE.md#mm-s83-leading-b-shallow-root-sign-extinction) | exact arbitrary-tail complement formula and sign extinction for every shallow root beginning with `b` |
| [`MM-S84`](SALVAGE.md#mm-s84-complete-shallow-root-terminal-normalization) | `(1,1)` target-trace shell, forced source upper length one, parser normalization to `R_c`, and exact terminal-match equivalence |
| [`MM-S85`](SALVAGE.md#mm-s85-parser-ray-singleton-adapter) | exact homogeneous parser ray, physical block transport, arbitrary-history singleton equation, shallow singleton extinction, and conditional deep `m≥β+3` classifier |
| [`MM-S86`](SALVAGE.md#mm-s86-two-block-singleton-source-classifier) | unit-ancestry quotient criterion, exact root shells, singleton-current extinction over every root, and canonical `R_c` long-current classifier |
| [`MM-S88`](SALVAGE.md#mm-s88-r_c-root-singleton-d_c-extinction) | exact `R_c`-root `D_c` discrepancy equation, suffix factorization, prefix-length contradiction, and complete two-block `D_c` extinction |
| [`MM-S89`](SALVAGE.md#mm-s89-complete-two-block-singleton-extinction) | target-independent `R_c` discrepancy identity, exact `D_b` shell and suffix factorization, coefficient bounds, and complete two-block singleton extinction |
| [`MM-S90`](SALVAGE.md#mm-s90-exact-singleton-tail-ancestry-equivalence) | nonzero lawful parser rays, automatic long-current unit ancestry, exact current-shape equivalence, and complementary singleton/all-`c` short grammar |
| [`MM-S91`](SALVAGE.md#mm-s91-exact-parser-gap-clean-ancestry-gate) | automatic integral gap descent, exact reduced-numerator criterion for primitive-gap coprimality, and a lawful shell counterexample to automatic gap-clean ancestry |
| [`MM-S94`](SALVAGE.md#mm-s94-three-block-singleton-chamber-classification) | positive singleton chamber, exact deep-root/`R_c` multi-current classifier, suffix/head grammar, and complete `R_c` singleton-current extinction |
| [`MM-S95`](SALVAGE.md#mm-s95-complete-three-block-singleton-current-extinction) | universal root quotient chamber, consecutive-singleton and deep-root singleton-current extinction, canonical current-multi theorem, and classifier conditional only on a multi-role intervener |
| [`MM-S96`](SALVAGE.md#mm-s96-contaminated-tail-factorwise-pole-gate) | exact current/inherited lower-code product divisibility, arbitrary-divisor and primewise support transfer, and a formal inherited-support saturation boundary |
| [`MM-S97`](SALVAGE.md#mm-s97-short-all-c-three-block-shell-grammar) | exact short all-`c` shells through width `β+1`, width-`β+2` five-depth, target-`D_c` reversed shell, and isolated target-`D_b` two-adic residual |
| [`MM-S98`](SALVAGE.md#mm-s98-long-r_c-gap-clean-ancestry-extinction) | exact normalized quotient `μ/H`, reduced-numerator coprimality, and complete gap-clean ancestry extinction for the long `R_c` three-block arm |
| [`MM-S100`](SALVAGE.md#mm-s100-complete-three-block-singleton-next-extinction) | quotient-one and mixed-prime extinction of both singleton interveners, forced multi/multi source, and unconditional three-block classifier |
| [`MM-S101`](SALVAGE.md#mm-s101-long-r_c-peeled-head-support-gate) | full long-head support product, exact `cb` saturation identity, `cc` fringe-residue gate, and arbitrary-divisor transfer into the current lower code |
| [`MM-S102`](SALVAGE.md#mm-s102-long-double-c-relative-gap-resonance) | exact smaller-gap head identity, `q_β∣Vq_s` support law, common-divisor decimal-period equivalence, and exceptional-prime grammar |
| [`MM-S103`](SALVAGE.md#mm-s103-long-terminal-head-collapse-extinction) | terminal-head calibrations, exact collapse to the two-block singleton equation, and complete long-`cb` chamber extinction |
| [`MM-S01`](SALVAGE.md#mm-s01-square-run-projective-normal-form) | invariant square-run plane, invertible `2 × 2` transfer, Möbius normalization, rank-one fracture grammar, and equivalence with pole avoidance |
| [`MM-S02`](SALVAGE.md#mm-s02-reset-zero-projective-peeling) | scaled transfer identity, exact two-shell classification of all poles, and reset-zero one-transfer avoidance |
| [`MM-O16`](SALVAGE.md#mm-o16-exact-delimiter-pair-obstruction) | generic ignored-pair immortality is formalized; paired common-kernel and cubic companion specializations are audited |
| [`MM-O18`](SALVAGE.md#mm-o18-forced-rule-companion-toggle-wall) | forced-rule semantic derivative, isolated-toggle Hankel determinant, five-channel factorization, toggle invertibility, and contradiction with a rank-two cube |
| [`MM-O21`](SALVAGE.md#mm-o21-sourcewise-finite-probe-blindness) | existence-preserving guard transform, collapse of every bounded Hankel section, forced-rule specialization, and universal bounded-probe computability wall |
| [`MM-O22`](SALVAGE.md#mm-o22-six-guard-parser-rank-wall) | witness-dependent `J₇-I₇` Hankel section, explicit inverse, seven-state exact lower bound, and forced-rule yes-source specialization |

`DecimalSetterMatrix`, `DecimalSetterFracture`, `DecimalSetterBridge`,
`RationalMatrixClearing`, and `DecimalSetterInteger` now formalize both the forward compiler and
the outer algebraic mortality converse. The explicit delimiter has ranks `3,2,1` at powers
`1,2,3`, stabilizes at its cube, and the mixed separator is exact. Regular physical spellings
decode to Neary roles, terminal matches produce zero words, denominator clearing yields three
integer `5 × 5` matrices, and every arbitrary zero word reduces to a parsed cube-free
singleton/shallow/deep square-pole frontier. The unresolved mathematical step is extinction of
those general square-reset states; the source map's primitive recursiveness is also unproved.
The exact reconstruction and promotion boundary are recorded in
[`audits/m53-setter-projective-2026-07-24.md`](audits/m53-setter-projective-2026-07-24.md).
The first projective peeling theorem and the bounded residue diagnostics are in
[`audits/setter-projective-peeling-2026-07-25.md`](audits/setter-projective-peeling-2026-07-25.md).
Formal promotion and the avoidance decision are tracked in
[#6](https://github.com/forever-and-ever/math/issues/6).

The generic two-state compiler [`M4-C01`](SALVAGE.md#m4-c01-two-state-pushout-compiler), the
exact toggle-fusion obstruction [`M4-O01`](SALVAGE.md#m4-o01-exact-toggle-fusion-leaves-an-immortal-core),
the two-private-state phase obstruction
[`M4-O02`](SALVAGE.md#m4-o02-two-private-state-phase-signature), and the closed-serialization
obstruction [`M4-O03`](SALVAGE.md#m4-o03-closed-serialization-collapse) are now Lean
declarations. The phase theorem uses the exact Neary lower scales. The serialization theorem
is an exact initial-queue criterion: a finite closed-token substitution halts precisely when
none of the tokens reachable from that queue lies on a dependency cycle. The exact-code
obstruction [`M4-O04`](SALVAGE.md#m4-o04-exact-internal-final-code-defect) is formalized from
first principles: noninjectivity of a binary free-monoid morphism forces its two letter images
to commute, contradicting the two explicit Neary macro upper words.

The positive overlap-queue compiler [`M4-C02`](SALVAGE.md#m4-c02-positive-overlap-queue-compiler)
is formalized in
[`MatrixMortality/OverlapQueue.lean`](MatrixMortality/OverlapQueue.lean). A binary two-state
queue consumes its open head and appends a role-dependent word. Four positive frame-cocycle
identities, empty-state isolation, and avoidance of one framed return suffice for an exact
equivalence between acceptance and mortality of three integer `4 × 4` matrices. The proof
quantifies over every positive physical word: `OverlapQueue.causality` forces an arbitrary
coefficient equality to be a genuine trace or to contain an earlier empty prefix. The same file
formalizes the source obstruction [`M4-O11`](SALVAGE.md#m4-o11-pure-deletion-necessity): every
accepted initial queue of length greater than one has a state-preserving role whose production
and cancellation words are both empty. The audit is
[`audits/m43-overlap-queue-2026-08-08.md`](audits/m43-overlap-queue-2026-08-08.md).

The zero-framed binary Lag specialization
[`M4-C03`](SALVAGE.md#m4-c03-zero-framed-binary-two-lag-compiler) is formalized in
[`MatrixMortality/OverlapLag.lean`](MatrixMortality/OverlapLag.lean). Lean identifies the
scanner step with literal context-2 Lag deletion, proves both directions of chronological trace
translation, translates empty-state isolation to singleton isolation and the framed-return
promise to avoidance of `10ⁿ⁺¹`, and composes the exact kernel to three integer `4 × 4`
matrices. The same module formalizes
[`M4-O12`](SALVAGE.md#m4-o12-terminal-frame-morphism-obstruction), the length contradiction
which kills direct terminal-to-frame morphic coding. The larger three-scanner classification
[`M4-S05`](SALVAGE.md#m4-s05-deletion-scanner-normal-form) is independently audited rather
than Lean-formalized. Its evidence boundary is recorded in
[`audits/m43-deletion-scanner-2026-08-08.md`](audits/m43-deletion-scanner-2026-08-08.md).

The Lag source itself is now closed by
[`M4-D01`](SALVAGE.md#m4-d01-zero-framed-binary-two-lag-decision), formalized in
[`MatrixMortality/OverlapLagDecision.lean`](MatrixMortality/OverlapLagDecision.lean). For every
positive `n` and arbitrary `U,V,W`, Lean proves

```text
Accepts(n,U,V,W) ↔ (n=1 ∧ U=ε) ∨ (V=ε ∧ U∈0*).
```

This classification is unconditional and yields a decision procedure without orbit simulation.
Under the existing compiler promises it also classifies mortality of the associated three
integer `4 × 4` matrices. The audit is
[`audits/m43-overlap-lag-decision-2026-08-10.md`](audits/m43-overlap-lag-decision-2026-08-10.md).

The reset scanner is independently decided, but remains outside the Lean ledger.
[`M4-D02`](SALVAGE.md#m4-d02-zero-framed-reset-scanner-decision) contracts complete rule
boundaries by zero-run reduction to a two-token quotient. Its accepting set is a direct equality
when `W` contains `1` and the regular language `(101|11)*10` when `W∈0*`. No auxiliary scanner
code was retained because the result deletes its own attack lane. The exact evidence boundary is
[`audits/m43-reset-scanner-decision-2026-08-10.md`](audits/m43-reset-scanner-decision-2026-08-10.md).

The periodic-conjugate scanner is likewise decided outside the Lean ledger.
[`M4-D03`](SALVAGE.md#m4-d03-periodic-conjugate-scanner-decision) computes the initial return,
normalizes `AP=KA` into primitive conjugate powers, and reduces every remaining promised orbit
to at most `#₁(K)` odd-gap tests. Its prefix telescope was independently reconstructed against
self-consumed appendants and malformed queues. This closes the final consumer of the audited
scanner semantics, so no scanner-specific Lean layer is retained. The evidence and exact use of
the `(R,A)` avoidance promise are in
[`audits/m43-periodic-conjugate-decision-2026-08-10.md`](audits/m43-periodic-conjugate-decision-2026-08-10.md).

The odd-phase macro cut [`M4-S01`](SALVAGE.md#m4-s01-odd-phase-macro-cut) remains reported.
Lean already defines the relevant phase residues and Table 2 tracks, but no theorem yet proves
the even-track invariant through every reachable queue or the induced macro solvability
equivalence. The direct first-return obstruction [`M4-O05`](SALVAGE.md#m4-o05-direct-two-state-first-return-recoding)
also remains reported. Neither claim enters the checked theorem ledger.

The finite-order monomial blade [`M4-M02`](SALVAGE.md#m4-m02-universal-monomial-cube-root-blade)
is parked after the audited closed-residue obstruction
[`M4-O07`](SALVAGE.md#m4-o07-closed-residue-monomial-obstruction). Its live replacement
[`M4-M03`](SALVAGE.md#m4-m03-parabolic-blade-and-bridge-grammar) is formalized in
[`MatrixMortality/ParabolicBlade.lean`](MatrixMortality/ParabolicBlade.lean). Lean checks the
open cube root's toggle action and invertibility, the nonzero rank-one physical blade, all six
infinite gap determinant pencils, the unique singular rank-two atom, every one-step instance of
the annihilator guard [`M4-O06`](SALVAGE.md#m4-o06-punctuation-image-annihilator), and nonzero
products through two singular incidences. It also proves the stronger all-length contraction:
an exceptional chain vanishes exactly when its induced `2 × 2` bridge word vanishes. The audit
and exact promotion boundary are
[`audits/m43-parabolic-blade-2026-08-05.md`](audits/m43-parabolic-blade-2026-08-05.md).

The residue-two obstruction [`M4-O08`](SALVAGE.md#m4-o08-residue-two-necessary-wall) is
formalized in
[`MatrixMortality/ParabolicResidueWall.lean`](MatrixMortality/ParabolicResidueWall.lean). After
one integral scaling and reduction modulo three, every residue-zero and residue-one atom acts on
two protected rays with nonzero weight. Lean therefore proves
`ParabolicBlade.residueTwoWall_wordProduct_ne_zero`: for every `β`, body, and word over
`Q(x,3j)` and `Q(x,3j+1)`, the product is nonzero. This subsumes and deletes the former
closed-phase theorem. The audit is
[`audits/m43-residue-two-wall-2026-08-05.md`](audits/m43-residue-two-wall-2026-08-05.md).

The residue-zero cone [`M4-S02`](SALVAGE.md#m4-s02-residue-zero-safe-bridge-cone) is audited
against the same transition formulas. It proves strict cone preservation and negative
determinant for every nonempty regular residue-zero bridge; the unformalized boundary is
arbitrary residue-one alternation, not the residue-zero compression.

The one-defect phase cut [`M4-S03`](SALVAGE.md#m4-s03-one-defect-phase-cut) is formalized in the
same module. `ParabolicBlade.oneDefect_wordProduct_ne_zero_of_same_residue` proves that arbitrary
safe contexts around one residue-two atom cannot vanish when their adjacent residues agree.
Together with safe-word nonvanishing and residue-two atom invertibility, only adjacency phases
`0|2|1` and `1|2|0` remain. The audit is
[`audits/m43-one-defect-phase-2026-08-07.md`](audits/m43-one-defect-phase-2026-08-07.md).

The arbitrary-switching exterior flag
[`M4-S04`](SALVAGE.md#m4-s04-arbitrary-switching-three-adic-exterior-flag) is formalized across
[`MatrixMortality/ParabolicExterior.lean`](MatrixMortality/ParabolicExterior.lean),
[`MatrixMortality/ParabolicFlag.lean`](MatrixMortality/ParabolicFlag.lean), and
[`MatrixMortality/ParabolicSafeFlag.lean`](MatrixMortality/ParabolicSafeFlag.lean). Lean checks
the complete adjugate exterior state, its exact left-multiplication law, and the bridge identity
making its first coordinate the singular wall. Every regular safe atom sends the two-sector
`3`-adic flag into the sector selected by its residue, even under arbitrary switching and
unbounded common-power cancellation. On the wall, the leftmost residue forces a strict
orientation of the other coordinates. This does not prove safe return because both sectors meet
the wall. The first exact wound is also checked: a regular residue-one `b` atom returns precisely
when `(12·3^β−1)(u+w)+2v=0`. The audit is
[`audits/m43-parabolic-flag-2026-08-08.md`](audits/m43-parabolic-flag-2026-08-08.md).

The arbitrary defect grammar
[`M4-S06`](SALVAGE.md#m4-s06-arbitrary-defect-bridge-grammar) is formalized in
[`MatrixMortality/ParabolicDefect.lean`](MatrixMortality/ParabolicDefect.lean). Lean proves
`A₂⁴=2I` for the protected-plane defect action and the complete four-periodic local-incidence
table. It factors every arbitrary cleared `3 × 3` residue skeleton into those incidences and
composes the result with the concrete integral numerators: every physical skeleton without a bad
internal run is nonzero over `ℚ`. This subsumes the one-defect phase cut `M4-S03`.

The same module proves the exact pure-defect reset: every nonempty block of residue-two atoms has
an invertible bridge. Every regular wall bridge is a nonzero rank-one outer product, and an
arbitrary chain of varying walls separated by arbitrary transports vanishes exactly at one
consecutive projective incidence. For wall exterior state `(0,v,w)`, the explicit cokernel is
`(v,-4w)`; it is nonzero on every regular wall word and annihilates the bridge. The exact checks
and evidence boundary are in
[`audits/m43-arbitrary-defect-2026-08-08.md`](audits/m43-arbitrary-defect-2026-08-08.md).

The one-sided wall-orbit normal form
[`M4-S07`](SALVAGE.md#m4-s07-one-sided-wall-orbit-normal-form) has a formal kernel spine in
[`MatrixMortality/ParabolicIncidence.lean`](MatrixMortality/ParabolicIncidence.lean). Lean
defines the canonical right kernel `coreLeftInverse ρ *ᵥ (adj(M) *ᵥ bladeKernel)`, proves that
the exceptional output factor maps it back to `adj(M) *ᵥ bladeKernel` on the wall, proves that
the bridge annihilates it, and proves nonvanishing for every regular wall word. The final
two-wall identity and its one-sided exterior target are independently audited rather than
claimed as formalized. The evidence boundary is
[`audits/m43-one-sided-wall-orbit-2026-08-11.md`](audits/m43-one-sided-wall-orbit-2026-08-11.md).

The safe-wall transport chamber
[`M4-S08`](SALVAGE.md#m4-s08-safe-wall-transport-chamber) is formalized in the same module.
`ParabolicBlade.safeWall_incidence_orients_transport` composes the checked wall orientation and
cokernel formula: a zero incidence with a nonempty safe right wall forces the nonzero transported
kernel into the strict valuation chamber selected by the wall's leftmost residue. The proof
handles a zero higher coordinate explicitly and otherwise transfers the strict inequality across
`v a=4 w b`, using that four is a `3`-adic unit.
`ParabolicBlade.safeWall_rejects_balanced_transport` then excludes every transported kernel with
two nonzero coordinates of equal `3`-adic valuation. The exact evidence boundary is
[`audits/m43-safe-wall-transport-2026-08-30.md`](audits/m43-safe-wall-transport-2026-08-30.md).

The uniform all-`b` defect-run exclusion
[`M4-S14`](SALVAGE.md#m4-s14-uniform-all-b-defect-run-exclusion) is formalized in
[`MatrixMortality/ParabolicLongDefect.lean`](MatrixMortality/ParabolicLongDefect.lean).
`ParabolicBlade.bDefectRun` is the physical product of an arbitrary wait list of residue-two
`b` atoms. `ParabolicBlade.bridge_bSafe_bDefectRun_bSafe_det_ne_zero` proves that every such run
between regular safe `b` endpoints has nonzero bridge determinant at `β=3`, without a parity or
nonemptiness hypothesis. Its invariant-cone proof tracks the exact `(−1)^length` exterior sign
and retains `b(1)` as the sole forbidden endpoint. This subsumes the one-defect formulas of
[`M4-S09`](SALVAGE.md#m4-s09-minimal-all-b-bad-run-exclusion) and replaces the deleted explicit
three-defect coefficient cores. The exact boundary is
[`audits/m43-uniform-all-b-defect-run-2026-08-30.md`](audits/m43-uniform-all-b-defect-run-2026-08-30.md).

The opposite double-`c` endpoint exclusion
[`M4-S15`](SALVAGE.md#m4-s15-opposite-double-c-endpoint-exclusion) is formalized in
[`MatrixMortality/ParabolicMixedEndpoint.lean`](MatrixMortality/ParabolicMixedEndpoint.lean).
`ParabolicBlade.bridge_cOne_bTwo_cZero_det` collects the exact determinant of
`c(3z+1)b(3x+2)c(3y)` into eight wait monomials in the native scale gap and code discrepancy.
`ParabolicBlade.bridge_cOne_bTwo_cZero_det_ne_zero` proves every coefficient positive from the
exact nonempty-code interval, including the sole quadratic `q²` coefficient competition. The
exact boundary is
[`audits/m43-opposite-double-c-endpoint-2026-08-30.md`](audits/m43-opposite-double-c-endpoint-2026-08-30.md).

The phase-zero left-`c` defect exclusion
[`M4-S16`](SALVAGE.md#m4-s16-phase-zero-left-c-defect-exclusion) is checked in the same module.
`ParabolicBlade.bridge_cZero_cTwo_bOne_det` collects the determinant of
`c(3z)c(3x+2)b(3y+1)` into four wait monomials, and
`ParabolicBlade.bridge_cZero_cTwo_bOne_det_ne_zero` proves all four coefficients positive from
`27<M` and `0≤L<M`. The module also checks the exact eight-coefficient core of the remaining
transposed `c(3z)b(3x+2)c(3y+1)` incidence, its factorization on `L=M−2`, and nonvanishing of
that factorization at natural waits. The exact boundary is
[`audits/m43-phase-zero-left-c-defect-2026-08-30.md`](audits/m43-phase-zero-left-c-defect-2026-08-30.md).

The phase-zero `c`-defect exclusion
[`M4-S10`](SALVAGE.md#m4-s10-phase-zero-c-defect-exclusion) is checked in the same module.
`ParabolicBlade.bridge_bZero_cTwo_bOne_det` computes the exact width-three determinant for
`b(3z)c(3x+2)b(3y+1)`. Its nonzero corollary proves all four wait-monomial coefficients positive
from the native code bounds for every nonempty body. The same module compresses the opposite
phase to one affine wait incidence and proves the uniform endpoint-coefficient difference that
fixes its root-interval width. See
[`audits/m43-phase-zero-c-defect-2026-08-30.md`](audits/m43-phase-zero-c-defect-2026-08-30.md).

The opposite `c`-defect cylinder exclusion
[`M4-S11`](SALVAGE.md#m4-s11-opposite-c-defect-cylinder-exclusion) is formalized in
[`MatrixMortality/ParabolicDefectCylinder.lean`](MatrixMortality/ParabolicDefectCylinder.lean).
`ParabolicBlade.bridge_bOne_cTwo_bZero_det_ne_zero` partitions every nonempty body into an all-`c`
word or a leading `c`-run followed by `b`, derives the exact ternary-code interval in each case,
and excludes every natural root of the compressed determinant. The two cylinders which meet one
integer force the remaining wait below one and then contradict their strict endpoint bounds. The
exact boundary is
[`audits/m43-opposite-c-defect-cylinder-2026-08-30.md`](audits/m43-opposite-c-defect-cylinder-2026-08-30.md).

The opposite right-`c` defect cylinder exclusion
[`M4-S17`](SALVAGE.md#m4-s17-opposite-right-c-defect-cylinder-exclusion) is formalized in the
same module. `ParabolicBlade.bridge_bOne_cTwo_cZero_det` compresses the exact determinant of
`b(3z+1)c(3x+2)c(3y)` to a weighted average of two rational roots.
`ParabolicBlade.bridge_bOne_cTwo_cZero_det_ne_zero` partitions the native body into its leading
`c`-run cylinders and places both roots in one open interval between consecutive natural
numbers. The exact boundary is
[`audits/m43-opposite-right-c-defect-cylinder-2026-08-31.md`](audits/m43-opposite-right-c-defect-cylinder-2026-08-31.md).

The phase-zero double-`c` parity cylinder
[`M4-S18`](SALVAGE.md#m4-s18-phase-zero-double-c-parity-cylinder) is checked in the same module.
`ParabolicBlade.bridge_bZero_cTwo_cOne_det` gives the primitive integral code-coordinate core of
`b(3z)c(3x+2)c(3y+1)`. The theorem
`ParabolicBlade.bridge_bZero_cTwo_cOne_det_ne_zero_of_odd_body` proves that it is `2` modulo four
whenever the body length and its number of `b` letters are both odd. The exact boundary is
[`audits/m43-phase-zero-double-c-parity-cylinder-2026-08-31.md`](audits/m43-phase-zero-double-c-parity-cylinder-2026-08-31.md).

The phase-zero right-`c` odd-length cylinder
[`M4-S19`](SALVAGE.md#m4-s19-phase-zero-right-c-odd-length-cylinder) is checked in the same
module. `ParabolicBlade.bridge_bZero_bTwo_cOne_det` gives the primitive integral
code-coordinate core of `b(3z)b(3x+2)c(3y+1)`. The theorem
`ParabolicBlade.bridge_bZero_bTwo_cOne_det_ne_zero_of_odd_body` proves that the core is `2`
modulo four for every odd-length body, independently of its code and all waits. The exact
boundary is
[`audits/m43-phase-zero-right-c-odd-length-cylinder-2026-08-31.md`](audits/m43-phase-zero-right-c-odd-length-cylinder-2026-08-31.md).

The phase-zero triple-`c` parity cylinder
[`M4-S20`](SALVAGE.md#m4-s20-phase-zero-triple-c-parity-cylinder) is checked in the same module.
`ParabolicBlade.bridge_cZero_cTwo_cOne_det` gives the primitive integral code-coordinate core of
`c(3z)c(3x+2)c(3y+1)`. The theorem
`ParabolicBlade.bridge_cZero_cTwo_cOne_det_ne_zero_of_odd_body` proves that the core is `2`
modulo four whenever the body length and its `b` count are odd. The exact boundary is
[`audits/m43-phase-zero-triple-c-parity-cylinder-2026-08-31.md`](audits/m43-phase-zero-triple-c-parity-cylinder-2026-08-31.md).

The phase-zero right-`c` parity rectangle
[`M4-S21`](SALVAGE.md#m4-s21-phase-zero-right-c-parity-rectangle) is checked in the same module.
`ParabolicBlade.bridge_bZero_bTwo_cOne_det_ne_zero_of_even_body_odd_b_count` proves nonvanishing
for every even-length body with odd `b` count. Together with `M4-S19`, this leaves only bodies
with even length and even `b` count. The exact theorem
`ParabolicBlade.bZeroBDefectCOneCodeCore_bbcc_factor` certifies why fixed 2-power congruences
cannot eliminate that rectangle: after removing the core's factor `32`, its `x=y=0` specialization
has an odd coefficient in `z`. The exact boundary is
[`audits/m43-phase-zero-right-c-parity-rectangle-2026-08-31.md`](audits/m43-phase-zero-right-c-parity-rectangle-2026-08-31.md).

The phase-zero right-`c` all-`c` ray exclusion
[`M4-S22`](SALVAGE.md#m4-s22-phase-zero-right-c-all-c-ray-exclusion) is checked in the same
module. `ParabolicBlade.bZeroBDefectCOneCodeCore_all_c_factor` splits the primitive core at
`C=S−1` into two wait pencils. The theorem
`ParabolicBlade.bridge_bZero_bTwo_cOne_det_ne_zero_of_c_run` proves that the scale pencil never
vanishes for a nonempty body and that the other pencil would force `214<x<215`. The exact
boundary is
[`audits/m43-phase-zero-right-c-all-c-ray-2026-08-31.md`](audits/m43-phase-zero-right-c-all-c-ray-2026-08-31.md).

The phase-zero right-`c` `bb`-body exclusion
[`M4-S23`](SALVAGE.md#m4-s23-phase-zero-right-c-bb-body-exclusion) is checked in the same
module. `ParabolicBlade.bZeroBDefectCOneCodeCore_bb_factor` proves that the exact core at the
tag coordinates of `bb` is `8` modulo `16` for every wait triple, and
`ParabolicBlade.bridge_bZero_bTwo_cOne_det_ne_zero_of_bb` transfers this integral obstruction
to the rational determinant. The exact boundary is
[`audits/m43-phase-zero-right-c-bb-body-2026-08-31.md`](audits/m43-phase-zero-right-c-bb-body-2026-08-31.md).

The complete phase-zero right-`c` all-`b` ray exclusion
[`M4-S24`](SALVAGE.md#m4-s24-phase-zero-right-c-all-b-ray-exclusion) is checked in
`MatrixMortality/ParabolicEvenBody.lean`. The theorem
`ParabolicBlade.bridge_bZero_bTwo_cOne_det_ne_zero_of_b_run` combines the odd-length blade,
six exact small-exponent residues, and a large-scale affine resultant argument to exclude every
nonempty all-`b` body. The exact boundary is
[`audits/m43-phase-zero-right-c-all-b-ray-2026-08-31.md`](audits/m43-phase-zero-right-c-all-b-ray-2026-08-31.md).

The phase-zero right-`c` complement blade
[`M4-S25`](SALVAGE.md#m4-s25-phase-zero-right-c-complement-blade) is checked in the same
module. `ParabolicBlade.tagComplementCode_append_b` and `tagComplementCode_append_c` give the
physical complement recurrence; `bridge_bZero_bTwo_cOne_det_ne_zero_of_complement_residue`
transfers the two exact modulo-sixteen core identities to the determinant. The exact boundary is
[`audits/m43-phase-zero-right-c-complement-blade-2026-08-31.md`](audits/m43-phase-zero-right-c-complement-blade-2026-08-31.md).

The phase-zero right-`c` complement SFFT
[`M4-S26`](SALVAGE.md#m4-s26-phase-zero-right-c-complement-sfft) is checked in the same module.
`ParabolicBlade.bZeroBDefectCOneCodeCore_complement_collect` exposes the bilinear coefficients;
`bZeroBDefectCOneComplement_discriminant` factors their discriminant; and
`bZeroBDefectCOneComplement_sfft` gives the resulting finite divisor equation. The physical
coordinate bound is `ParabolicBlade.tagComplementCode_global_bound`. The exact boundary is
[`audits/m43-phase-zero-right-c-complement-sfft-2026-08-31.md`](audits/m43-phase-zero-right-c-complement-sfft-2026-08-31.md).

The phase-zero right-`c` thin-complement cone
[`M4-S27`](SALVAGE.md#m4-s27-phase-zero-right-c-thin-complement-cone) is checked in the same
module. `ParabolicBlade.bZeroBDefectCOneCodeCore_thin_decomposition` splits the core into its
all-`c` pencil plus a coefficient-positive complement term.
`bZeroBDefectCOneCodeCore_ne_zero_of_thin_complement` proves the rational cone theorem, and
`bridge_bZero_bTwo_cOne_det_ne_zero_of_thin_complement` transfers its physical specialization
to the determinant. The exact boundary is
[`audits/m43-phase-zero-right-c-thin-complement-2026-08-31.md`](audits/m43-phase-zero-right-c-thin-complement-2026-08-31.md).

The phase-zero right-`c` long-leading-`c` cylinder
[`M4-S28`](SALVAGE.md#m4-s28-phase-zero-right-c-long-leading-c-cylinder) is checked in the same
module. `ParabolicBlade.tagComplementCode_cons_c` and
`tagComplementCode_replicate_c_append` prove that a leading `c` run preserves the complement;
`tagComplementCode_pos_of_mem_b` proves positivity for mixed tails; and
`bridge_bZero_bTwo_cOne_det_ne_zero_of_long_c_prefix` combines the global complement bound
with `M4-S27`. The exact boundary is
[`audits/m43-phase-zero-right-c-long-c-prefix-2026-08-31.md`](audits/m43-phase-zero-right-c-long-c-prefix-2026-08-31.md).

The phase-zero right-`c` first-`b` density cylinder
[`M4-S29`](SALVAGE.md#m4-s29-phase-zero-right-c-first-b-density-cylinder) is checked in the same
module. `ParabolicBlade.tagComplementCode_append` proves the affine concatenation law,
`tagComplementCode_cons_b` isolates the first `b` contribution, and
`tagComplementCode_first_b_density` proves both exact interval endpoints from the global
complement bound. The exact boundary is
[`audits/m43-phase-zero-right-c-first-b-density-2026-08-31.md`](audits/m43-phase-zero-right-c-first-b-density-2026-08-31.md).

The phase-zero right-`c` zero-wait complement cone
[`M4-S30`](SALVAGE.md#m4-s30-phase-zero-right-c-zero-wait-complement-cone) is checked in the same
module. `ParabolicBlade.bZeroBDefectCOneCodeCore_pos_of_zero_wait_large_complement` collects the
zero-wait core and proves positivity from one exact coefficient gap. The exact boundary is
[`audits/m43-phase-zero-right-c-zero-wait-cone-2026-08-31.md`](audits/m43-phase-zero-right-c-zero-wait-cone-2026-08-31.md).

The phase-zero right-`c` trailing arithmetic
[`M4-S31`](SALVAGE.md#m4-s31-phase-zero-right-c-trailing-arithmetic) is checked in
`MatrixMortality/ParabolicTrailing.lean`. `ParabolicBlade.tagComplementCode_append_b_c_run`
and `tagComplementCode_b_cofactor_mod_three` expose the exact complement valuation;
`bZeroBDefectCOneTrailing_resultant` factors the primitive cross-resultant; and
`bZeroBDefectCOneCodeCore_trailing_decomposition` isolates the trailing scale. The exact
boundary is
[`audits/m43-phase-zero-right-c-trailing-arithmetic-2026-08-31.md`](audits/m43-phase-zero-right-c-trailing-arithmetic-2026-08-31.md).

The global phase-zero right-`c` middle-wait bound
[`M4-S32`](SALVAGE.md#m4-s32-phase-zero-right-c-global-middle-wait-bound) is checked in
`MatrixMortality/ParabolicWaitBounds.lean`.
`ParabolicBlade.tagComplementCode_first_b_sharp_upper` retains the integral endpoint gap in
every first-`b` density cylinder, while `bZeroBDefectCOne_y_lt_of_first_b` and its closed-form
corollary prove `y≤51767` for every core zero. The exact boundary is
[`audits/m43-phase-zero-right-c-middle-wait-bound-2026-08-31.md`](audits/m43-phase-zero-right-c-middle-wait-bound-2026-08-31.md).

The outer-wait-`211` SFFT reduction
[`M4-S33`](SALVAGE.md#m4-s33-phase-zero-right-c-x211-divisor-chamber) is checked in
`MatrixMortality/ParabolicFirstBOneSFFT.lean`.
`ParabolicBlade.bZeroBDefectCOneCodeCore_x211_normal_form` exposes the four-term bilinear
core; `bZeroBDefectCOneSfft_identity` and `bZeroBDefectCOneSfft_eq_of_core_zero` give the exact
divisor equation; the reconstruction, residue, positivity, and four resultant theorems supply
its arithmetic interface. No nonvanishing claim is attached to this reduction. The exact
boundary is
[`audits/m43-phase-zero-right-c-x211-sfft-2026-08-31.md`](audits/m43-phase-zero-right-c-x211-sfft-2026-08-31.md).

The second-first-`b` extinction
[`M4-S34`](SALVAGE.md#m4-s34-phase-zero-right-c-second-first-b-extinction) is checked across
`MatrixMortality/ParabolicFirstBTwo.lean`,
`MatrixMortality/ParabolicFirstBTwoReduction.lean`, the four
`MatrixMortality/ParabolicFirstBTwoTail*.lean` certificate modules, and
`MatrixMortality/ParabolicFirstBTwoClosure.lean`. The root envelope contracts the unbounded
wait plane to 77 exact `(x,y)` pairs. The repository-owned generator computes rational corner
signs and gaps, while the emitted Lean terms independently recheck every corner with
`norm_num`; `ParabolicBlade.firstBTwoTail_root_eq_exception` exposes the sole endpoint and
`bZeroBDefectCOneCodeCore_ccb_ne_zero_of_even_b_count` closes the parity cylinder. The exact
boundary is
[`audits/m43-phase-zero-right-c-second-first-b-extinction-2026-08-31.md`](audits/m43-phase-zero-right-c-second-first-b-extinction-2026-08-31.md).

The generic first-`b` position gap
[`M4-S35`](SALVAGE.md#m4-s35-phase-zero-right-c-first-b-position-gap) is checked in
`MatrixMortality/ParabolicEvenBody.lean`.
`ParabolicBlade.tagComplementCode_first_b_position_gap` proves, for every threshold `k`, the
exact weak/strict dichotomy separating first-`b` positions at most `k` from all later positions.
The proof is a structural induction on the threshold and tag word; it uses the exact first-`b`
cylinder and global complement bound, with no search. The exact boundary is
[`audits/m43-phase-zero-right-c-first-b-position-gap-2026-08-31.md`](audits/m43-phase-zero-right-c-first-b-position-gap-2026-08-31.md).

The bounded outer-wait-`211` extinction
[`M4-S36`](SALVAGE.md#m4-s36-phase-zero-right-c-bounded-x211-extinction) is checked across
`MatrixMortality/ParabolicFirstBOneValuation.lean`,
`MatrixMortality/ParabolicFirstBOneFunnel.lean`,
`MatrixMortality/ParabolicFirstBOneClosure.lean`, and
`MatrixMortality/ParabolicFirstBOnePhysical.lean`.
`ParabolicBlade.firstBOneX211ValuationEnvelope_of_core_zero` derives the exact truncated
3-adic allocation from a physical core zero;
`firstBOneX211DensityEnvelope_of_core_zero` derives the cleared density inequalities;
`firstBOneX211Candidate_of_envelopes` reduces the bounded chamber to ten exact triples; and
`bZeroBDefectCOneCodeCore_x211_ne_zero_of_bounds` composes their strict grammar gaps into the
final nonvanishing theorem. `firstBOneX211DensityEnvelope_unbounded_inner_ray` checks that the
density envelope alone contains every `z≥394` at `h=j=0`, `y=39726`. The generated classifier
is reproduced by
`scripts/generate-parabolic-first-b-one-funnel.py`. Its exact boundary is
[`audits/m43-phase-zero-right-c-bounded-x211-extinction-2026-08-31.md`](audits/m43-phase-zero-right-c-bounded-x211-extinction-2026-08-31.md).

The next-`b` position extinction
[`M4-S37`](SALVAGE.md#m4-s37-phase-zero-right-c-x211-position-extinction) is checked in
`MatrixMortality/ParabolicFirstBOnePosition.lean` and
`MatrixMortality/ParabolicFirstBOnePhysical.lean`.
`ParabolicBlade.firstBOneX211_large_position_strip` removes the powers carrying `h` and `j`;
`firstBOneX211_large_position_y_cases` classifies the resulting common displacement;
`firstBOneX211_position_lt_thirteen_of_envelopes` contradicts all eleven waits through the
valuation shell; and `bZeroBDefectCOneCodeCore_x211_ne_zero_of_run_and_inner_bounds` composes
that result with S36. Its exact boundary is
[`audits/m43-phase-zero-right-c-x211-position-extinction-2026-08-31.md`](audits/m43-phase-zero-right-c-x211-position-extinction-2026-08-31.md).

The trailing-run extinction
[`M4-S38`](SALVAGE.md#m4-s38-phase-zero-right-c-x211-run-extinction) is checked in
`MatrixMortality/ParabolicFirstBOneRun.lean` and
`MatrixMortality/ParabolicFirstBOnePhysical.lean`.
`ParabolicBlade.firstBOneX211RunEnvelope_of_core_zero` extracts the exact SFFT order sum and
universal inner-wait congruence from the displayed run coordinates;
`firstBOneX211_run_lt_six_of_envelopes` reduces every `h≥6` branch to exact root chambers and
contradicts density or the order sum; and
`bZeroBDefectCOneCodeCore_x211_ne_zero_of_inner_bound` derives the run and position bounds
before invoking the bounded certificate. Its exact boundary is
[`audits/m43-phase-zero-right-c-x211-run-extinction-2026-08-31.md`](audits/m43-phase-zero-right-c-x211-run-extinction-2026-08-31.md).

The large-inner extinction
[`M4-S39`](SALVAGE.md#m4-s39-phase-zero-right-c-x211-large-inner-extinction) is checked across
`MatrixMortality/ParabolicFirstBOneInnerCore.lean`, the generated
`MatrixMortality/ParabolicFirstBOneInnerCertificate*.lean` shards, and
`MatrixMortality/ParabolicFirstBOneInner.lean`.
`ParabolicBlade.firstBOneX211SuffixCore_of_core_zero` extracts the exact affine suffix
equation; `firstBOneX211LargeInnerCandidate_of_envelope` contracts every `z≥3^13` solution to
155 `(j,y)` chambers; and
`firstBOneX211SuffixCore_false_of_large_inner_candidate` rechecks their depth-three grammar
certificate. `bZeroBDefectCOneCodeCore_x211_ne_zero` composes that result with M4-S38, while
`bridge_bZero_bTwo_cOne_det_ne_zero_of_cb_x211_even_b_count` derives the grammar
decompositions from even `b` parity and exposes the determinant-level cylinder theorem. The
generator is reproduced by `scripts/generate-parabolic-first-b-one-inner.py`. Its exact
boundary is
[`audits/m43-phase-zero-right-c-x211-large-inner-extinction-2026-08-31.md`](audits/m43-phase-zero-right-c-x211-large-inner-extinction-2026-08-31.md).

The outer-wait cap
[`M4-S40`](SALVAGE.md#m4-s40-phase-zero-right-c-outer-wait-cap) is checked in
`MatrixMortality/ParabolicWaitBounds.lean`.
`ParabolicBlade.bZeroBDefectCOne_x_le_211_of_first_b_one_density` proves the rational density
cylinder: zero middle wait falls to M4-S30, while positive middle wait makes the core strictly
positive from `x=212` onward by exact outer- and middle-slope identities.
`bZeroBDefectCOne_x_le_211_of_first_b_one` derives its hypotheses from a physical `cb` body,
and `bridge_bZero_bTwo_cOne_det_zero_implies_x_le_211_of_cb` exposes the determinant-level
implication. Its exact boundary is
[`audits/m43-phase-zero-right-c-outer-wait-cap-2026-08-31.md`](audits/m43-phase-zero-right-c-outer-wait-cap-2026-08-31.md).

The uniform lower-range classification
[`M4-S41`](SALVAGE.md#m4-s41-phase-zero-right-c-lower-range-classification) is checked across
`MatrixMortality/ParabolicFirstBOneOuterCore.lean`, the generated
`MatrixMortality/ParabolicFirstBOneOuterCertificate*.lean` shards, and
`MatrixMortality/ParabolicFirstBOneOuter.lean`.
`ParabolicBlade.firstBOneOuterRootCandidate_of_core_zero` traps every physical zero with
`x≤210` in 22 compressed root-window ranges containing 113 exact `(x,y)` pairs.
`firstBOneOuterCandidate_of_root_candidate` rechecks the density rectangle for every pair and
leaves five suffix chambers, while `firstBOneOuterCandidate_of_core_zero` supplies the physical
first-`b` decomposition. The deterministic certificate is reproduced by
`scripts/generate-parabolic-first-b-one-outer.py`. Its exact boundary is
[`audits/m43-phase-zero-right-c-lower-range-classification-2026-09-01.md`](audits/m43-phase-zero-right-c-lower-range-classification-2026-09-01.md).

The complete first-`b`-after-one-`c` extinction
[`M4-S42`](SALVAGE.md#m4-s42-phase-zero-right-c-first-b-one-extinction) is checked across
`MatrixMortality/ParabolicFirstBOneOuterSuffixCore.lean`, the generated
`MatrixMortality/ParabolicFirstBOneOuterSuffixCertificate*.lean` shards, and
`MatrixMortality/ParabolicFirstBOneOuterClosure.lean`.
`ParabolicBlade.firstBOneOuterSuffixCore_of_core_zero` extracts the uniform integer suffix
balance; `firstBOneOuterRay_z_lt_1448` cuts the sole ray by the strict position-zero grammar
gap; and the generated 96-node interval tree eliminates the remaining bounded chambers.
`bZeroBDefectCOneCodeCore_cb_ne_zero_of_mem_b` composes M4-S40, M4-S39, M4-S41, and the terminal
certificate, while `bridge_bZero_bTwo_cOne_det_ne_zero_of_cb_even_b_count` exposes the complete
determinant-level cylinder theorem. The generator is reproduced by
`scripts/generate-parabolic-first-b-one-outer-suffix.py`. Its exact boundary is
[`audits/m43-phase-zero-right-c-first-b-one-extinction-2026-09-01.md`](audits/m43-phase-zero-right-c-first-b-one-extinction-2026-09-01.md).

The later first-`b` extinction
[`M4-S43`](SALVAGE.md#m4-s43-phase-zero-right-c-later-first-b-extinction) is checked across
`MatrixMortality/ParabolicFirstBLateCore.lean`,
`MatrixMortality/ParabolicFirstBLateReduction.lean`,
`MatrixMortality/ParabolicFirstBLateTailCore.lean`, the four generated
`MatrixMortality/ParabolicFirstBLateCertificate*.lean` shards,
`MatrixMortality/ParabolicFirstBLateBoundary.lean`, and
`MatrixMortality/ParabolicFirstBLateClosure.lean`.
`ParabolicBlade.firstBLateRootCandidate_of_core_zero` contracts every `y≥2` zero at first-`b`
positions `3` through `11` to 44 exact `(k,x,y)` points;
`firstBLateTail_false_of_candidate` eliminates their complete tail cylinders through 66 exact
or envelope rectangle leaves. The boundary module handles `y=0,1` separately and reduces its
three outer survivors to an open inner-root gap or one of two exact suffix-density gaps.
`bZeroBDefectCOneCodeCore_late_ne_zero_of_mem_b` composes the three middle-wait strata, while
`bridge_bZero_bTwo_cOne_det_ne_zero_of_late_even_b_count` exposes the determinant theorem for
every even-`b` body in these nine cylinders. The generator is reproduced by
`scripts/generate-parabolic-first-b-late-tail.py`. Its exact boundary is
[`audits/m43-phase-zero-right-c-later-first-b-extinction-2026-09-01.md`](audits/m43-phase-zero-right-c-later-first-b-extinction-2026-09-01.md).
The residue-zero `c`-endpoint exclusion
[`M4-S12`](SALVAGE.md#m4-s12-residue-zero-c-endpoint-exclusion) is checked in the same module.
`ParabolicBlade.bridge_cZero_bTwo_bOne_det` and
`ParabolicBlade.bridge_bOne_bTwo_cZero_det` compute the two exact width-three determinants with a
`b` defect and a body-dependent `c` atom at the residue-zero safe endpoint. Their nonzero
corollaries derive positivity of all remaining coefficients from the native nonempty-code
interval. The exact boundary is
[`audits/m43-residue-zero-c-endpoints-2026-08-30.md`](audits/m43-residue-zero-c-endpoints-2026-08-30.md).

The residue-one left `c`-endpoint exclusion
[`M4-S13`](SALVAGE.md#m4-s13-residue-one-left-c-endpoint-exclusion) is also checked there.
`ParabolicBlade.bridge_cOne_bTwo_bZero_det` collects the exact determinant of
`c(3z+1)b(3x+2)b(3y)` into eight wait monomials.
`ParabolicBlade.bridge_cOne_bTwo_bZero_det_ne_zero` proves every coefficient positive from the
coarse native code interval. The exact boundary is
[`audits/m43-residue-one-left-c-endpoint-2026-08-30.md`](audits/m43-residue-one-left-c-endpoint-2026-08-30.md).

The original fixed-ray semantic route is obstructed by
[`M4-O14`](SALVAGE.md#m4-o14-original-semantic-endpoint-obstruction), formalized in
[`MatrixMortality/ParabolicSemanticObstruction.lean`](MatrixMortality/ParabolicSemanticObstruction.lean).
Lean identifies the complete ternary correspondence middle as a fixed conjugate of
`sidePcpMatrix`, proves that every original complete gap evaluates to it, composes arbitrary
complete tile words, and computes their exceptional bridge determinant. The determinant is
strictly negative for every nonempty complete Neary word, so such a word cannot be a wall. For
arbitrary fixed endpoint rays, vanishing on the correct formal terminal plane `Y=tX+m, τ=tσ`
forces vanishing on the entire compulsory length plane. The proof does not classify coincidences
confined to the discrete code locus.

The same module formalizes the conditional identity
[`M4-C04`](SALVAGE.md#m4-c04-original-mixed-gap-endpoint-compiler). Two explicit endpoint ray
equations make one semantic bridge followed by the empty bridge vanish exactly on the
four-parameter Neary terminal equation. Complete semantic contexts cannot reach either ray, so
both endpoint words must contain incomplete gaps. The exact evidence boundary is
[`audits/m43-original-semantic-obstruction-2026-08-10.md`](audits/m43-original-semantic-obstruction-2026-08-10.md).

The retuned semantic boundary
[`M4-M04`](SALVAGE.md#m4-m04-retuned-semantic-boundary) is formalized in
[`MatrixMortality/ParabolicRetuned.lean`](MatrixMortality/ParabolicRetuned.lean) and
[`MatrixMortality/ParabolicRetunedBoundary.lean`](MatrixMortality/ParabolicRetunedBoundary.lean).
Lean proves the fixed root cube, all six reduced-atom determinant pencils, and uniqueness of the
gap-two `b` singularity under the source hypotheses. A sparse ternary side normal form evaluates
every complete Neary word without reversal. Its exceptional bridge determinant vanishes exactly
on the terminal equation and, after paired decoding, exactly on `pairedCoefficient = 0`.

The bridge is realized by a literal word over the root and two data generators. A fixed physical
minor is `-2052·3^β` times its determinant; explicit retractions recover the bridge and prove the
context never vanishes. On a terminal match the context is a nonzero outer product with fixed
right row `(-1,(15·3^β+3)/2,28,24)`, and right multiplication kills the context exactly when it
kills this row. Every complete-gap continuation preserves the row's first coordinate, so any
annihilator must use an incomplete root gap. The audit is
[`audits/m43-retuned-semantic-boundary-2026-08-08.md`](audits/m43-retuned-semantic-boundary-2026-08-08.md).

The fixed-row closure is refuted by
[`M4-O13`](SALVAGE.md#m4-o13-retuned-pseudo-terminal-obstruction), formalized in
[`MatrixMortality/ParabolicRetunedObstruction.lean`](MatrixMortality/ParabolicRetunedObstruction.lean).
For the admissible nonhalting source `(β,body)=(3,bbcc)`, Lean proves that a literal length-100
word with one gap-thirty pseudo-production is a nonzero outer product with terminal row
`(-1,204,28,24)`. Appending an arbitrary physical word gives zero exactly when that word
annihilates the row. The same module proves the legal tag orbit cycles and hence has no genuine
terminal match. The exact evidence boundary is
[`audits/m43-retuned-pseudo-terminal-obstruction-2026-08-10.md`](audits/m43-retuned-pseudo-terminal-obstruction-2026-08-10.md).

The same gap-thirty pseudo-production refutes the original conditional endpoint architecture.
[`M4-O15`](SALVAGE.md#m4-o15-original-pseudo-terminal-endpoint-obstruction) evaluates the
malformed atom and the complete poison word in the original side-normal semantics. Lean proves
that the admissible source `(β,body)=(3,bbcc)` has no terminal word, while every instantiation
of the `M4-C04` endpoint hypotheses kills a regular 33-tile middle containing `(b,30)`. Thus
endpoint failure destroys completeness and endpoint success destroys soundness.

The orthogonal free-group punctuation mechanism
[`M4-M05`](SALVAGE.md#m4-m05-boundary-guarded-homogeneous-punctuation) has two formal layers.
[`MatrixMortality/SchottkyPunctuation.lean`](MatrixMortality/SchottkyPunctuation.lean) defines
the four-dimensional left--right action `B.adjugateᵀ⊗A`, proves its multiplication law and
unimodularity, and computes its fixed row--column coefficient as the determinant of the first
columns of `A` and `B`. The explicit Schottky ping-pong argument making this coefficient an
equality detector is audited rather than Lean-checked.

[`MatrixMortality/TerminalTile.lean`](MatrixMortality/TerminalTile.lean) now proves the generic
boundary-fold theorem `mortal_boundaryOuter_iff`. For any unit data family, fixed
left and right data words are absorbed into the two rays of one rank-one separator; mortality is
equivalent to a zero scalar on one bounded interior word, with a converse over every placement
and number of separators. No source compiler from Carvalho's four-letter marker-tail equation to
positive binary fixed-boundary equality is claimed.

[`MatrixMortality/ExtendableBinaryBoundary.lean`](MatrixMortality/ExtendableBinaryBoundary.lean)
closes the endomorphism-extendable part of that source problem. If one positive morphism is the
other followed by an ambient endomorphism, `boundaryEquation_iff_endoTwistedConjugator` turns
the four-boundary equality into one endomorphism-twisted conjugacy equation on the lower positive
trace. `endoTwistedConjugator_iff_stabilizer_mul` identifies all group solutions as one twisted-
stabilizer coset, and
`exists_boundaryEquation_iff_trace_inter_endoTwisted_nonempty` retains the exact positive-word
constraint. The free-group decision layer and effective extension test are audited in
[`m43-endomorphism-extendable-boundary-2026-08-30.md`](audits/m43-endomorphism-extendable-boundary-2026-08-30.md).

No `M₄(3)` undecidability theorem follows from the present corpus. The exhaustive promised
positive overlap-queue source class, the retuned fixed-row closure, the original fixed-ray
formal-plane compiler, and the four-parameter `M4-C04` endpoint architecture are closed. The
original matrix lane retains exterior collision avoidance and syntax-sensitive semantics. The
free-cancellation lane retains the positive binary fixed-boundary compiler and its opposing
fixed-rank decision problem.

## Modules

| File | Responsibility |
| --- | --- |
| `Computability.lean` | primitive-recursive closure lemmas used by the explicit compilers |
| `WordMorphism.lean` | free-monoid morphism laws and consecutive-repeat closure of fixed-boundary equations |
| `FinitePositiveImage.lean` | inverse closure of submonoids in finite groups and collapse of positive closure to group closure |
| `MatrixSemigroup.lean` | shared word semantics, projective-neutral insertion, mortality transports, common-image restriction, transposition, and zero padding |
| `LinearRepresentation.lean` | finite Hankel sections and exact-realization state lower bounds |
| `BoundaryTax.lean` | generic finite-witness two-channel boundary tax |
| `InterfaceCompression.lean` | hypothesis-free compression of arbitrary transitions and factored cuts of any rank to bridge paths, with the scalar form for rank-one cuts |
| `ReturnFamily.lean` | split finite-rank return normal form and matrix-valued block-Hankel witnesses |
| `CubicReturn.lean` | pure-cubic arbitrary-word collapse and automatic genericity of the one-singular normal form |
| `CubicReturnNonPure.lean` | non-pure physical endpoints, fixed return recurrence, scalar-defect norm, continuant state projection, and exact unselected-wait obstructions |
| `CubicContinuantRadix.lean` | free binary affine radix stack inside the fixed non-pure cubic terminal language |
| `CubicContinuantReader.lean` | positive projective inverses for both cubic radix letters and the exact opposite-mismatch cancellation |
| `CubicContinuantNeutrality.lean` | contextual insertion/deletion invariance of correct projective-identity read-write blocks |
| `CubicContinuantMismatchClock.lean` | contracting signed-error clock and exact endpoint zero test for balanced cubic radix comparisons |
| `CubicContinuantSelfBalance.lean` | 2-adic and 5-adic rejection of every incorrect cubic-comparator cleanup count |
| `CubicContinuantPunctuation.lean` | unique singular return, scalar-bridge reduction, and exact terminal-row aliases and bounded bridge cores of the fixed cubic language |
| `CubicContinuantEndpoint.lean` | separator-adapted endpoint chart and exact reduction of the fixed cubic bridge language to accepting-ray reachability |
| `CubicContinuantInternalPump.lean` | infinite internal-ray bridge pumps and a nonaccepting source-merge obstruction to naive endpoint decoding |
| `CubicContinuantBinaryPump.lean` | free literal binary first-hit bridge language on two safe non-scalar stabilizer loops |
| `CubicContinuantTransversePump.lean` | projectively free transverse binary loop monoid and generic ray-stabilizer zero-observation congruence |
| `CubicContinuantSourceDecoder.lean` | modulo-197 and real-shell decoder for the binary pump action on the original separator source |
| `EdgeCompression.lean` | exact adjacent-edge compression for split finite-rank families |
| `TwoPlaneEdges.lean` | compatible two-plane realization of a `2 × 2` edge square and exact rank-two certificates |
| `ReverseEdge.lean` | generic projective-incidence reverse compiler, basis adaptation, and all-path converse |
| `ProjectiveIncidence.lean` | exceptional-source geometry and all-word unit normalization for projective incidence |
| `ProjectiveCollatz.lean` | exact shortcut-Collatz predecessor language, 3-adic malformed-word guard, and normalized GPI₂ reduction |
| `RankTwoPunctuation.lean` | intrinsic generic-incidence reduction of the unique hard one-loop edge stratum |
| `PolynomialPencil.lean` | coefficient support and exact evaluation of words over affine matrix pencils |
| `PrimitiveDivisor.lean` | cyclotomic support, nonprimitive index-prime valuations, and Bang–Zsigmondy above exponent two |
| `ReturnSquare.lean` | exact rank-`(3,2)` laboratory, bridge normal form, and two-return square cage |
| `ReturnSquareDynamics.lean` | homogeneous projective trap and outer negative immortality wall |
| `ReturnSquarePrimePower.lean` | bridge-polynomial root support and finite quotient walls |
| `ReturnSquareClassification.lean` | complete prime-power ReturnSquare parameter classification |
| `ReturnSquareComposite.lean` | arbitrary-base root support, positive-valuation synchronization, and the divisibility-chain fracture |
| `ReturnSquareFractionPullback.lean` | full fraction pullback, denominator-prime shell grammar, and exact four-wall residue laws |
| `ReturnSquareFractionFiniteWall.lean` | denominator-cleared fractional cuts and fixed/signed cyclotomic finite walls |
| `ReturnSquareGeometricCenter.lean` | exact geometric center-chain exponents and critical zero-residue exclusion |
| `ReturnSquareGeometricResidue.lean` | equal-scale zero-residue transition and odd signed-center exclusion |
| `ReturnSquareTailAdjugate.lean` | head-separated adjugate tail incidence and fixed positive-valuation tail weight |
| `ReturnSquarePureDenominator.lean` | integral pure-denominator tail expansion, deep-prime synchronization, and proper-rest pivot certificate |
| `ReturnSquarePureDenominatorDescent.lean` | exact affine adjugate ratio and global finite pure-denominator descent certificate |
| `ReturnSquareFiniteCertificate.lean` | computable finite word enumerators and the uniform reduced-positive-fraction ReturnSquare decision procedure |
| `ReturnSquareTax.lean` | exact four-state lower bound for literal reversible-stack returns |
| `ReturnSquareNoGo.lean` | quadratic-pencil reversible-squaring obstruction and blind-scaling collapse |
| `ReturnJordan.lean` | parity-Jordan rail rigidity and modular immortality certificate |
| `ReturnConvert.lean` | minimal two-scale return pencil and nonresonant multi-return zero |
| `ProjectiveLine.lean` | total affine-chart presentation of `ℙ¹` and exact unit-word ray action |
| `SymmetricSquareCollision.lean` | covariant Sym² representation, gapped tangent collision test, full-rank cost, two-ray Veronese-plane obstruction, and fixed full-rank leakage no-go |
| `SymmetricSquareLeakage.lean` | rank-two leakage kernel line, tensor similitude bifurcation, and common rational-point or algebraic-pair obstruction |
| `SymmetricSquareLeakageTaxonomy.lean` | dual rank-one quadratic, singular fixed-leakage classification, unified three-ray corollary, and exact two-ray blindness witness |
| `CongruenceBlindOrbit.lean` | free rational shear orbit, trivial source stabilizer, projective all-modulus CRT closure, and a whole-matrix congruence ghost away from nineteen |
| `ShearEuclidean.lean` | Euclidean chamber growth, determinant-one coprimality, and finite projective syntax bounds for the fixed step-three shear orbit |
| `TransverseDilationOrbit.lean` | free diagonal--parabolic ping-pong, bounded stabilizer recurrence, and a promised-empty trivial-stabilizer false inverse ray of proper height |
| `InverseOrbitRecurrence.lean` | exact integer-box cardinality, finite stabilizer and nonreachability certificates, the prefix-count rate, and proper height escape |
| `AffineGroupOrbit.lean` | translation-kernel quotient and trivial-kernel fixed-point structure for rational affine groups |
| `PadicValuation.lean` | nonzero rational p-adic shells, unequal-valuation calculus, and the adjacent-unit odd-prime obstruction |
| `PeriodicShell.lean` | exact affine schedule composition, rational all-unit periodic cycles, and the published nonfree benchmark relation |
| `MixedPrimeDebt.lean` | exact wait walls, debt recurrence and predecessor fans, cross-length collision arithmetic, the accepted fixed-source ray, and its forced-exit surface |
| `MixedPrimeDebtBoundary.lean` | same-length collision rigidity and exact saturation of the remaining three-adic carrier orientation |
| `MixedPrimeExit.lean` | universal critical-shell exit classification, two-candidate post-exit length reduction, and translated-letter count for the full fixed-source continuation cone |
| `MixedPrimeRealTrap.lean` | invariant real trap, exterior contraction bounds, guarded backward saturation, and the sharp ternary predecessor nucleus |
| `MixedPrimeRealTrapReset.lean` | full normalized pole branch, its unbounded period-fifty guarded depth-reset family, fixed-source feeder, exact two-/three-adic profile, and target injectivity |
| `MixedPrimeRealTrapAddress.lean` | exact fixed-source trisection into three normalized-mantissa rays and one-candidate membership |
| `MixedPrimeSpectator.lean` | invariant spectator-prime denominator skeleton for every shell prefix and first exit |
| `MixedPrimeFiveCarry.lean` | exact one-step and tail-dependent shell-guard periods, finite residue classifiers, and sharp precision loss through unit zero preimages |
| `MixedPrimeRealTrapDepth.lean` | exact deep target/wait shift, nonempty predecessor-set collapse, and twelve-class guarded target-depth normalization |
| `MixedPrimeRealTrapMantissa.lean` | complete reverse mantissa address, centered lower-branch gcd, exact two-/three-adic cancellation recurrence, and guarded secondary-wall fixed points at every depth at least seven |
| `MixedPrimeRealTrapWall.lean` | finite reduced unit secondary-wall graph, bounded three-adic denominator loss, eventual periodicity, fixed-component recognition, and canonical depth labels |
| `MixedPrimeRealTrapExcursion.lean` | exact upper and middle normalized coordinates, absorbing four-divisible denominator cone, and the complete lower-wall two-adic exit trichotomy |
| `MixedPrimeRealTrapReturn.lean` | exact wall-to-odd two-cycle family, primitive reduced coordinates, guarded return waits, depth-pair uniqueness, strict infinitude, and boundary accumulation |
| `MixedPrimeRealTrapSaturation.lean` | arbitrary finite excursion embedding, wall-anchored periodic certificates, exact valuation guards, and factor-universal schedule language |
| `MixedPrimeRealTrapCentralizer.lean` | fixed-endpoint periodic-point centralizer equivalence and exact slope-kernel/collision-source fibre split |
| `MixedPrimeKernel.lean` | raw mixed-prime affine action, contextual composition, an infinite odd-length kernel family from length 29, and three independent length-30 relations |
| `MixedPrimeNormalization.lean` | exact homogeneous odd-family relations, persistence under independent normalization scaling, and the two-seed cancellative pump |
| `ReturnGuard.lean` | three-mode amalgamated return algebra, split mortality compiler, and exact state lower bound |
| `ReturnGuardDynamics.lean` | permanent trap, ready-tail grammar, and deterministic physical mortality equivalence |
| `ReturnGuardShift.lean` | shifted prefix decoder and affine reciprocal-residual transport |
| `ReturnGuardGauss.lean` | canonical residual coordinate, exact branch spheres, and guarded-step conjugacy |
| `ReturnGuardAddress.lean` | finite inverse-address mortality grammar and branch fixed-point incompatibility |
| `ReturnGuardArithmetic.lean` | primitive-pair recurrence and cyclotomic reset-or-cancellation sieve |
| `ReturnGuardTerminalGate.lean` | squarefree reset witnesses, full primitive cyclotomic absorption, and terminal height gates |
| `ReturnGuardQuotient.lean` | exact-order finite projective automata, swallowed-factor semantics, and safe invariant certificates |
| `ReturnGuardIntegralLift.lean` | canonical rational pairs, decoded-to-integral execution lifting, and quotient certificates of physical immortality |
| `ReturnGuardQuotientCompleteness.lean` | zero-wait terminal kernel, cancellation-reachability completeness, and synchronized-product no-amplification |
| `ReturnGuardDriftCertificate.lean` | exact drift-divisor certificate classification, cyclic subgroup criterion, and executable finite test |
| `ReturnGuardCumulative.lean` | chronological product algebra, pre-final Casoratian localization, content-free cumulative endpoint execution, exact second-order recurrence, reset-ancestry pullback, primitive endpoint projectivization, odd-reset-defect immortality, and derived primitive content |
| `ReturnGuardContinued.lean` | exact moving-divisor allocation, fixed-cusp complete quotients, primitive prequotient and Jacobi-tail transport, recurrent-boundary reverse persistence, record-ascent content budget, and order-three decoder |
| `ReturnGuardBoundary.lean` | depth-two universal-boundary reset ball, valuation-wall immortality, and primewise reset-defect necessity |
| `ReturnGuardSmith.lean` | signed content split, positive-cone primitive-height gain, nonmaximal contraction, maximal-step isolation, and diagonalized gauged cocycle |
| `ReturnGuardPeriodicity.lean` | exact denominator recurrence and explicit record-ascent, wait, content, and numerator ceilings |
| `ReturnGuardFiniteOrbit.lean` | bounded primitive endpoint streams, their finite state box, repetition, and eventual periodicity |
| `ReturnGuardFrame.lean` | evaluation-frame coboundary and reset-shell localization of transverse depth |
| `ReturnGuardGap.lean` | exact residual similarity, rational projective gaps, height envelopes, and fixed-macro pumping |
| `ReturnGuardPumping.lean` | arbitrary repeated-factor pumping between decoded orbit checkpoints |
| `ReturnGuardEndpoint.lean` | terminal-centered divisor recurrence, whole-word determinant factorization, complementary forward/reverse contents, and coefficient-prime obstructions |
| `ReturnGuardEndpointCompleteness.lean` | complete positive endpoint language, fixed distinguished-prime flag and reset kernel, and exact endpoint Smith weight |
| `ReturnGuardAdelic.lean` | content-weighted height bounds, strong primitive pressure, complete cyclotomic complement, and exact exterior-product conservation |
| `ReturnGuardResonance.lean` | nonresonant descent, resonance localization, and corrected nested readiness |
| `ReturnGuardRail.lean` | polynomial divisibility and rational affine-wait rail obstruction |
| `ReturnGuardExamples.lean` | mortal and periodic guards, endpoint boundary certificates, and ready order-breaking reset-ball ejection |
| `ReturnGuardCounterorbit.lean` | exact forced continuation and trap termination of the proposed order-breaking counterorbit |
| `ReturnGuardTransverseReservoir.lean` | exact primitive period-three contents and unbounded transverse reverse mass invisible to its fixed reset orbit |
| `ReturnGuardPeriodicShadow.lean` | fixed-reset periodic-shadow family, uniform all-corridor descent obstruction, and fixed-depth unbounded endpoint-height obstruction |
| `ReturnGuardQuotientExamples.lean` | four-state modulo-eleven certificate excluding every primitive terminal execution of the period-three guard |
| `BinaryDefect.lean` | binary two-word defect theorem and exact Neary macro obstruction |
| `CHHNPacking.lean` | generic two-slot CHHN packing and six-state finite-Hankel kernels |
| `CHHNPackingRank.lean` | all-placement exact six-state lower bound for the Neary packing |
| `ClosedSubstitution.lean` | exact reachable-cycle criterion for finite closed-token queues |
| `FullMatrixAlgebra.lean` | generic full-algebra certificate from invertible physical contexts around a rank-one word |
| `PhaseSignature.lean` | two-private-state cyclic phase obstruction and Neary instantiation |
| `SideNormal.lean` | side-normal word-pair calculus, common upper plane, boundary coefficient, and terminal-match semantics |
| `ControllerPushout.lean` | arbitrary finite-controller pushout, total suffix decoder, and transposed prefix decoder |
| `TwoStatePushout.lean` | rule/erasure specialization, exact rank classification, and integer mortality compiler |
| `TwoStateObstructions.lean` | exact local toggle-fusion and contextual delimiter-pair immortality obstructions |
| `OverlapQueue.lean` | positive two-frame queue semantics, arbitrary-word causality, exact mortality compiler, and pure-deletion necessity |
| `OverlapLag.lean` | literal binary context-2 Lag kernel, promise translation, mortality composition, and terminal-frame morphism obstruction |
| `OverlapLagDecision.lean` | unconditional syntactic decision of the zero-framed binary context-2 Lag kernel |
| `IndexedExecution.lean` | exact finite relational execution and closure views |
| `TagQueue.lean` | tag steps, indexed execution specializations, and generic history soundness |
| `PrefixResidual.lean` | canonical oriented prefix residuals, generic tag-history paths, and completion semantics |
| `NearyEncoding.lean` | four ordinary tiles, synchronization, source equivalence, and composed reductions |
| `MarkedTerminal.lean` | fresh marker, primitive terminality, and binary recoding |
| `TernaryEncoding.lean` | injective nonzero ternary representation |
| `PCPEncoding.lean` | `3 × 3` word-pair morphism and equality entry |
| `TerminalTile.lean` | arbitrary rank-one chains, fracture at every separator, and fixed-boundary folding into separator rays |
| `SchottkyPunctuation.lean` | four-dimensional integral left--right action and homogeneous first-column incidence coefficient |
| `CyclicBinaryBoundary.lean` | cyclic-side fixed-boundary equality as a weighted trace/corridor intersection in `G × ℤ` |
| `ExtendableBinaryBoundary.lean` | ambient-endomorphism reduction, twisted-stabilizer coset, and exact positive-trace intersection |
| `TerminalReduction.lean` | rational and integer fixed-boundary mortality compiler |
| `TerminalSource.lean` | generic primitive extraction and GPCP bridge |
| `PairedCompression.lean` | reset/toggle specialization, explicit coordinate certificates, and arbitrary-word decoding |
| `PairedBinaryPrefixTax.lean` | trailing-toggle zero-language equivalence, common-plane boundary absorption, and exact variable-fibre prefix rank taxes |
| `ParabolicBlade.lean` | open cube root, nonzero mixed blade, complete atom grammar, annihilator guards, and exact `2 × 2` exceptional-chain contraction |
| `ParabolicResidueWall.lean` | integral residue-{0,1} atom numerators, modulo-three two-ray action, and the necessity of residue two |
| `ParabolicExterior.lean` | complete adjugate exterior state, bridge-wall coordinate, and four normalized safe actions |
| `ParabolicFlag.lean` | valuation relations and the four arbitrary-cancellation atom invariants |
| `ParabolicSafeFlag.lean` | arbitrary safe-word flag, wall orientation, and exact residue-one `b` wound |
| `ParabolicDefect.lean` | complete defect-run residue grammar, exact minimal all-`b`, phase-zero `c`-defect, and three one-`c` endpoint exclusions, pure-defect bridge reset, and consecutive-wall projective fracture |
| `ParabolicSemanticObstruction.lean` | complete-block determinant wall and fixed-ray formal terminal-plane obstruction |
| `ParabolicIncidence.lean` | canonical nonzero right kernel of every regular wall bridge |
| `ParabolicRetuned.lean` | retuned open root, sparse ternary code, determinant pencils, and unique gap-two singular atom |
| `ParabolicRetunedBoundary.lean` | complete-gap semantics, literal physical contexts, fixed terminal minor and row, and complete-gap annihilator obstruction |
| `ParabolicRetunedObstruction.lean` | explicit malformed terminal no-instance defeating the retuned fixed-row and original endpoint closures |
| `SetterShear.lean` | boundary-calibrated side-basis shear, internal separator invariance, and transfer-tail gauge obstruction |
| `SetterJFraction.lean` | exact decimal coefficient boxes and the hyperbolic-block/elliptic-product obstruction |
| `RationalMatrixClearing.lean` | generic finite rational denominator clearing and exact mortality preservation |
| `DecimalSetterMatrix.lean` | explicit decimal `5 × 5` setter, delimiter ranks, regular decoder, internal separator, and forward rational compiler |
| `DecimalSetterFracture.lean` | greedy delimiter-cube fracture and complete arbitrary-product scalar-bridge normal form |
| `DecimalSetterBridge.lean` | recursive cube elimination, exhaustive triple-free block parser, mortality-equivalent pole frontier, and exact shallow generalized raw-head adapter |
| `DecimalSetterBridgeRay.lean` | exact homogeneous quotient of the bridge recurrence, singleton-pole equation, shallow singleton extinction, and unit-peeled deep singleton classifier |
| `DecimalSetterRootRay.lean` | intrinsic unit-ancestry shell criterion, root-ray shells, and complete two-block singleton-source classification |
| `DecimalSetterRuleCRootSingleton.lean` | exact `R_c`-root `D_c` discrepancy equation and complete parser-lawful two-block `D_c` singleton extinction |
| `DecimalSetterTwoBlockSingleton.lean` | exact `R_c`-root `D_b` discrepancy, shell-driven suffix contradiction, and complete parser-lawful two-block singleton extinction |
| `DecimalSetterSingletonAncestry.lean` | nonzero lawful parser rays and exact equivalence between older unit peeled ancestry and the long multi-role current shape at a singleton pole |
| `DecimalSetterMinimumBody.lean` | one-`R_c` terminal normalization, minimum-body lawful shallow pole, exact parsed frontier witness, and compiler-image length separation |
| `DecimalSetterInteger.lean` | explicit three-label integer `M₅(3)` family and forward Neary compiler |
| `DecimalSetterArithmetic.lean` | decimal setter centered carry, reciprocal recurrence, coupled `2`/`5` target shells, and successive-pole valuation balance |
| `DecimalSetterCarry.lean` | two-reset successive-pole identities, joint depth constraints, exact decimal suffix exhaustion, first-transfer prefix separation, and the ordinary depth-two A/B shell forest |
| `DecimalSetterChamber.lean` | exact decimal pole chambers, both ordinary A-to-A length-two extinctions, and the emitted-body grammar certificate |
| `DecimalSetterResonance.lean` | complete ordinary depth-two A-to-B and B-to-A extinction, phase-word exhaustion, and compiler-envelope specialization |
| `DecimalSetterDepth.lean` | recursive two-unit carrier; length-two and singleton-current extinction; exact all-`D_c` raw-head extinction; sharp `m≥β+3` abstract multi-to-singleton classification; initial raw-head exclusion; compatible last-digit two-cycle obstruction |
| `DecimalSetterAncestry.lean` | primitive gap factor; exact reciprocal and periodic raw two-`c` prime support; arbitrary-history prime-support propagation and radical saturation; physical all-erasure full-gap lower code and first-entry extinction; denominator-ancestry reduction; full-gap, factorwise, and gcd-saturated quotient gates for a singleton target |
| `DecimalSetterSuffix.lean` | bounded-suffix Hensel cycles, exact inverse-cylinder contraction, first-cylinder collision, forward decoding, and arbitrary two-prime depth transport |
| `DecimalSetterBranchSeparation.lean` | complete hidden-branch separation and the exact asymmetric later-tail shell forced by a branch-switch collision |
| `DecimalSetterMultitransfer.lean` | extinction of all three swapped-ternary frontier shapes under the analogous decimal carrier shells |
| `DecimalSetterPositioned.lean` | rightmost-marker suffix calculus; exact unit coefficient under arbitrary earlier markers; complete all-erasure raw-head-to-multi extinction |
| `DecimalSetterPhase.lean` | phase-erasure companion; exact rightmost-rule shell trichotomy; leading-`R_c` all-`D_c` raw-entry extinction |
| `DecimalSetterRuleResonance.lean` | exact all-`D_c` five-depth frontier; rightmost-rule/rightmost-`b` minimum-resonance grammar |
| `SwappedSetterThresholdCarry.lean` | exact multiplicative target cross-product, finite balanced suffix carry, Neary macro contractions, and the full-erasure-tail terminal cut |
| `SwappedSetterCarrierGap.lean` | exact integral centered-carrier lift, raw gap factorization, and primitive one- and two-deletion counterexamples to reachability-only gap invariants |
| `DecimalSetterRuleCoefficient.lean` | normalized rule-arm coefficients and complete b-bearing distinguished raw-entry extinction |
| `DecimalSetterPositionTwo.lean` | two-adic companion divisibility and all-`c` position-two rightmost-rule extinction |
| `SwappedSetterCarrierResonance.lean` | target-coupled primitive normalization, deep-gap last-step resonance, and the full-erasure-tail pole adapter |
| `DecimalSetterAllCRule.lean` | normalized later-frontier collisions and complete all-`c` rightmost-rule extinction |
| `SwappedSetterPredecessorCylinder.lean` | unique high-precision predecessor cylinder at a nonterminal full-tail pole, literal-deletion numerator consequence, and sharpness on the distinguished deletion spine |
| `SwappedSetterBackwardResonance.lean` | backward deep-numerator resonance, exact high-precision ancestry cylinder, literal-deletion numerator/gap toggle, and the zero-carrier terminal fork |
| `DecimalSetterRuleEntry.lean` | exhaustive b-bearing/all-`c` split and complete rule-bearing first-entry extinction |
| `DecimalSetterFirstEntry.lean` | exhaustive phase factorization and complete distinguished raw-head first-entry extinction |
| `SwappedSetterSequentialDoubleDeletion.lean` | direct full-tail extinction for the distinguished sequential two-deletion carrier and elimination of the backward toggle's zero-gap survivor |
| `SwappedSetterThreeBlockFrontier.lean` | exact primitive three-block pullback from a full-tail pole to the unique cylinder at the physical block before two singleton deletions |
| `SwappedSetterReachableCylinder.lean` | closed width-three ordinary-reset witness showing that the non-`D_c` predecessor cylinder is physically reachable and cannot be killed locally |
| `SwappedSetterCylinderCharge.lean` | exact locally earliest three-block charge chain coupling the predecessor cylinder through both deletion resonances to the target's matched-tail suffix carry |
| `SwappedSetterTargetMultiplier.lean` | unique primitive target multiplier, unconditional target-prefix unit, and exact braid transport to the predecessor-cylinder unit |
| `SwappedSetterTargetResidue.lean` | three-adic unit chain and first-mismatch residue pullback from the target prefix through both singleton deletions to the initial cylinder quotient |
| `SwappedSetterEmptyFrontRay.lean` | exact local empty-front `D_b;D_c;D_c` backward family, shell and predecessor-cylinder formulas, and terminal-run gap valuation classification |
| `SwappedSetterDeletionCContraction.lean` | exact inverse singleton-`D_c` gcd chamber, Farey-height contraction criterion, physical recurrence adapter, and limiting contraction ratio |
| `SwappedSetterEmptyFrontChamber.lean` | terminal lower bound for empty-front seeds, physical `b`-leading exclusion from the deletion-contraction interval, and canonical `(R_c,D_b)` gap estimate |
| `SwappedSetterPostRcDbAutomaton.lean` | exact canonical post-`D_c` intercept bounds and the reusable two-state affine next-block automaton |
| `SwappedSetterPostRcDbChamber.lean` | physical ternary length partition, signed first-colour classification, and conditional total no-reentry theorem |
| `SwappedSetterPrimitivePullback.lean` | exact raw inverse-block coordinates and preservation criterion for half-head divisibility through primitive cancellation |
| `SwappedSetterPrimitiveSeedAdapter.lean` | positive primitive empty-front seed coordinates and target-code control of their half-head content |
| `SwappedSetterNormalizationCollapse.lean` | exact abstract width-six witness refuting one- and two-step Farey expansion under local hypotheses alone |
| `SwappedSetterUniversalEntryGap.lean` | uniform physical contraction-chamber gap, exact affine post-`D_c` ceiling, and short-lower successor frontier |
| `PairedMortality.lean` | common-column mortality converse and exact integer `4 × 4` family |
| `PhaseFracture.lean` | phase normalization and dimension-free projective-identification contradiction |
| `PhaseRigidity.lean` | checked local role algebra, discrepancy commutators, and invariant-pencil rigidity |
| `HistoryFracture.lean` | null-history counterexample, minimum-body base-five encoder, and integral mortality lift |
| `TransverseHistory.lean` | injective mixed-radix transverse orbit, exact minimum-body zero language, and uniform terminal-row obstruction |
| `TransverseLineAtlas.lean` | six-carrier normal form for singular data with a projectively involutive toggle and terminal-section dimension bound |
| `TransverseLineHardCore.lean` | exact one-plane embedding of two-generator projective incidence into the identity-toggle transverse atlas |
| `TransverseInfiniteAtlas.lean` | exact rank-two data family with an injectively infinite carrier-plane orbit under a nonprojective diagonal toggle |
| `BranchingHistory.lean` | fixed `bcbc` terminal forks and affine positional lower bounds |
| `SeparatedTwoCOrbit.lean` | exact coupled entry and periodic nonhalting orbits for an infinite separated two-`c` width-three family |
| `SeparatedTwoCResidue.lean` | exact halting certificate for the separated diagonal residue `n≡8 (mod 9)` |
| `TransverseInfiniteCollision.lean` | exact `bcbc` terminal/nonterminal collision for the letter-blind infinite-carrier generator |
| `TransverseSeparatedAtlas.lean` | distinct rank-two data escape retaining the infinite carrier section and uniformly separating the first `bcbc` fork |
| `SeparatedTwoCCantor.lean` | exact active-pair macros, width-three head bisimulation, finite Cantor-defect forcing, and halting for `n≡5 (mod 9)` |
| `TransverseSeparatedForkNoGo.lean` | quotient-commutator terminal-fork obstruction and exceptional-fibre collision closing the distinct-data candidate |
| `SeparatedTwoCResidueTwo.lean` | six-event active-`c` cut, canonical four-`c` reproduction macro, and halting for `n≡2,20 (mod 27)` and `n≡11 (mod 81)` |
| `SeparatedTwoCDiagonal.lean` | exact one/two-block return maps, finite injective centered-division extinction, and the complete diagonal classification |
| `SeparatedTwoCShear.lean` | canonical cycle law for every nontrivial even two-`c` body off middle phase two, coupled entry on a sheared diagonal, and four-/six-/ten-active-`c` drainage including mixed crossing strokes |
| `SeparatedTwoCShearNucleus.lean` | centered `D/T` pair normal form, exact partial inverse-ternary map, finite image-gap extinction, and closure of all four phase-mismatched sheared families |
| `TerminalForkCore.lean` | representation-independent one-or-two-dimensional invariant fork core forced by exact `bcbc` recognition |
| `AffineRecognizer.lean` | generic singular three-state guard-and-carry representation calculus |
| `BranchingRecognizer.lean` | complete `bcbc` residual grammar and rational three-state recognizer |
| `MixedBranchingHistory.lean` | equal-length mixed terminal grammar and exact raw-toggle normal form |
| `MixedBranchingRecognizer.lean` | complete inverse carry graph and integral three-state same-zero recognizer |
| `MixedBranchingPersistentGuard.lean` | even persistent-guard family preserving the complete `bcbcbb` zero language with full-rank data `b` |
| `GuardedTwoStateLift.lean` | arbitrary odd two-state orbit, singular scalar gate, full-rank persistent lift, and exact source-family same-zero interface |
| `GuardedMixedPrimeBridge.lean` | homogeneous mixed-prime block-code endpoint semantics, automatic parity, `bcbc` three-map necessity, and letterwise-code obstruction |
| `GuardedMixedPrimeFork.lean` | injective affine-word calculus, forced flat/nested macro equality, fork-kernel dichotomy, and common-fixed-point obstruction |
| `GuardedMixedPrimeLiteralNoGo.lean` | equal-length fork-equation split, two-point affine rigidity, literal macro extinction, and mandatory mixed-prime kernel collision |
| `GuardedMixedPrimeReducedKernel.lean` | context cancellation, reduced fork collision, positive-macro necessity, exact fixed-point balance, and exterior toggle geometry |
| `GuardedMixedPrimeForkCrossing.lean` | exact fork-crossing factorization, four physical order chains, slope-conditioned leading-run cylinders, and Cassaigne address ambiguity |
| `GuardedMixedPrimeForkQuotient.lean` | full-triple centralizer collapse, the exact length-312 critical Cassaigne fork, its common fixed point and monogenic action collapse, and endpoint rejection |
| `GuardedMixedPrimeOddFamilyParikh.lean` | uniform balanced-prefix/suffix classification and seven-cell contextual obstruction for the infinite odd kernel family |
| `TwoSeedPumpPropagation.lean` | two-dimensional Cayley-Hamilton span and exact propagation of side-contextual word pumps from depths zero and one |
| `MixedPrimeMacroAddress.lean` | free binary affine submonoid generated by `DT,TD`, with exact offset code and two-sided modular decoding |
| `MixedPrimeOddFamilyCloakNoGo.lean` | exact prefix-cloak obstruction for both orientations of the infinite odd kernel family |
| `MixedPrimeAddressInterleavingCollapse.lean` | three-probe single-cut decomposition, mixed-prime slope homogeneity, and odd-family endpoint-cut classification |
| `MixedPrimeAddressSandwich.lean` | five-probe double-insertion collapse, exact two-sided kernel sandwich comparison, cut trichotomy, and literal `bcbc` length sieve |
| `GuardedMixedPrimePumpedCuts.lean` | reusable pumping calculus, seven certified kernel families, and balanced-prefix transport recurrence |
| `GuardedMixedPrimePumpedContext.lean` | exact all-depth cut census for seven pumped kernel families, uniform moving-cell extinction, and finite family-six exceptional residue |
| `MixedPrimeMacroComparator.lean` | globally injective scalar address code and exact equal-length commutator/five-factor address comparators |
| `MixedPrimeAddressForkNoGo.lean` | aligned-address monoid law and impossibility of carrying the complete forced endpoint fork inside it |
| `MixedPrimeAddressWrapperNoGo.lean` | cancellation obstruction for a common two-sided phase-breaking wrapper around address interiors |
| `MixedPrimeKernelCloakedAddress.lean` | prefix and suffix kernel cloaks yielding raw-distinct arbitrary-length address comparators |
| `ExpandingHistoryNoGo.lean` | reset-affine orbit, finite reverse automaton, regularity, and universal computability obstruction |
| `CancellativeProjectiveNoGo.lean` | paired residual conic, finite support-rank closure, cancellative role fractions, and projective commutator rigidity |
| `PairedInverseChamber.lean` | one-turn residual chambers, protected formal inverse states, and positive forward-cone separation |
| `PositiveFreeCancellation.lean` | positive `F₂` cover, finite-fibre pumping, singular quotient absorption, and rank-six syntax wall |
| `DirectedCancellation.lean` | direct finiteness and value/zero-context obstructions to one-way cancellation absorption |
| `StableConeCompression.lean` | exact image factorization of separator-bracketed stable block words |
| `DirectedCancellationCountermodel.lean` | positive rank-two monotonicity and A4-order countermodel |
| `PairedRank.lean` | uniform exact rank-four certificate for the paired scalar series |
| `PairedBoundaryTax.lean` | exact six-state lower bound for diagonal paired-series bridges |
| `PairedBinary.lean` | total two-bit decoder and exact six-state scalar representation |
| `PairedBinaryContexts.lean` | closed paired-binary generator actions, physical context words, and source arithmetic |
| `PairedBinaryContextsClosed.lean` | explicit six-column and six-row physical context matrices |
| `PairedBinaryContextsNonsingular.lean` | modulo-nine pivot certificates and invertibility of both context matrices |
| `PairedBinaryFullAlgebra.lean` | canonical mortality alphabet and the full `M₆(ℚ)` physical-product span theorem |
| `ScheduledBinary.lean` | cyclic-controller specialization, source semantics, and malformed-word converse |
| `ScheduledBinaryRank.lean` | exact width-three rank-five certificate and universal exact-state lower bound |
| `WidthThreeSparseBody.lean` | termination of every coupled width-three body with at most one `c` |
| `WidthThreeAdjacentBody.lean` | exact adjacent-two-`c` cycles and constructive coupled-orbit decision |
| `WeightedTransducer.lean` | deterministic matrix transducers and the arbitrary-word block-row theorem |
| `PrefixMortality.lean` | complete prefix decoder, twelve-dimensional realization, and ten-dimensional common-image restriction |
| `PrefixContexts.lean` | closed ten-state generators, internal rank-one word, and physical contexts |
| `PrefixContextsClosed.lean` | Krylov-adapted reachable and observable context matrices |
| `PrefixContextsNonsingular.lean` | polynomial and congruence certificates for both context matrices |
| `PrefixFullAlgebra.lean` | full `M₁₀(ℚ)` product span and exact internal-sandwich lower bound |
| `NearyCrossRatioNoGo.lean` | scalar-weighted binary-face quotient law and all three Neary cross-ratio failures |
| `ThreePhaseBinaryNoGo.lean` | exact positional four-role cube factorization and a certified malformed false witness |
| `ChangedSeparatorTail.lean` | tilted separator code, injectivity chamber, and exact zero-language transport |
| `ChangedSeparatorRealization.lean` | total rational `3+3+2+1` return realization |
| `ChangedSeparatorZeroMoment.lean` | exact toggle return assembled from independent entry certificates |
| `ChangedSeparatorMomentOne.lean` | exact first data return |
| `ChangedSeparatorMomentTwo.lean` | exact second data return |
| `ChangedSeparatorMomentThree.lean` | exact first geometric-tail return |
| `ChangedSeparatorTransitionPowers.lean` | closed transition-power action on the emitted and tail bases |
| `ChangedSeparatorTailMoments.lean` | geometric tail recurrence for every later return |
| `TiltedGeometricHankel.lean` | uniform exact dimension-nine lower bound for the benchmark tilted geometric-tail family |
| `SingularReturnFamily.lean` | mortality-preserving return compression for singular transition matrices |
| `ChangedSeparatorMortality.lean` | complete rational and canonical-integer nine-dimensional mortality equivalence |
| `RationalClearing.lean` | mortality-preserving common-denominator clearing for finite rational matrix families |
| `EffectiveRational.lean` | primitive-recursive unreduced fractions and finite common-denominator clearing |
| `ChangedSeparatorEffectivity.lean` | primitive-recursive integer nine-dimensional pair and exact rational scaling |
| `LintAudit.lean` | package-wide default mathlib environment lint |
| `AxiomAudit.lean` | transitive axioms of publication-facing declarations |
| `Undecidability/UniversalMachine.lean` | verified two-tape interpreter for mathlib code halting |
| `Undecidability/FiniteTM0.lean` | finite-state restriction of supported `TM0` machines |
| `Undecidability/SeededTM2.lean` | exact rooting of `TM2` machines at an arbitrary source label |
| `Undecidability/UniversalTM0.lean` | fixed universal binary `TM0` machine and primitive-recursive input |
| `Undecidability/TM0ToRead.lean` | exact binary `TM0` normalization to read-state machines |
| `Undecidability/CockeMinsky.lean` | explicit deletion-width-two phase algebra and machine semantics |
| `Undecidability/CockeMinskyAvoidance.lean` | canonical exact halt-avoiding simulation, ordinary views, and reflection |
| `Undecidability/CyclicTag.lean` | two-tag semantics and the one-hot cyclic-tag simulation |
| `Undecidability/CyclicTagAvoidance.lean` | distinguished-phase avoidance and firing reflection |
| `Undecidability/TwoTagSource.lean` | verified finite two-tag sources and their Cook cyclic consequences |
| `Undecidability/Tracks.lean` | typed fixed-stride track serialization and recovery |
| `Undecidability/TagExecution.lean` | exact finite executions, sliced-track recovery, and congruence-head drainage |
| `Undecidability/NearyCompiler.lean` | exact Table 2 words, tracks, padding, leading-`b` invariant, and arithmetic envelope |
| `Undecidability/NearySimulation.lean` | traversal semantics of raw, bit, epsilon, and halting objects |
| `Undecidability/NearyData.lean` | garbage calculus, token invariant, and ordinary cyclic pulses |
| `Undecidability/NearyExecution.lean` | literal initialization, first-firing extraction, and the complete post-seed halting cascade |
| `Undecidability/NearySource.lean` | compositional Cook–Neary compiler and leading-`b` membership for verified restricted-tag sources |
| `Undecidability/UniversalTwoTag.lean` | fixed universal finite two-tag system and primitive-recursive source queue |
| `Undecidability/UniversalNearySource.lean` | fixed universal restricted-tag source, independent of the target matrix construction |
| `Undecidability/UniversalMortality35.lean`, `UniversalMortality44.lean`, `UniversalMortality92.lean`, `UniversalBinary.lean`, `UniversalPacking.lean` | individual primitive-recursive endpoint reductions; `UniversalNeary.lean` remains their aggregate |
| `Undecidability/NearyProblems.lean` | canonical `Fin 4` and `Fin 5` target instances |
| `MacroIrreducibility.lean` | exact nonerasing Neary role-macro lower bound |
| `TernaryClosedBlockNoGo.lean` | paired-Parikh independence, exact erasing macro lower bound, block semantics, and closed-return arithmetic |
| `WordDiscrepancy.lean` | first-mismatch permanence and exact signed free-monoid residual dynamics |
| `PriorityAffineResidual.lean` | exact compilation of priority-affine guards into nested-zero-test counter macros |
| `PriorityTriangularResidual.lean` | exact destructive drain-loop transfer and strict reset separation from finite translations |
| `FunctionalPhaseNoGo.lean` | positive quotient lifting, complete three-functional-phase weighting, cycle products, and the sharp fork |
| `EndpointPrefixCompiler.lean` | prefix-normal traces, endpoint-forcing three-pair compiler, underflow witness, and drift budget |
| `Undecidability/PairedProblems.lean` | canonical four-matrix target instance and structural promises |
| `Undecidability/BinaryProblems.lean` | canonical structured `Z₆(2)` instance |
| `Undecidability/PrefixProblems.lean` | canonical `M₁₀(2)` instance and all zero-padded dimensions |
| `Undecidability/ChangedSeparatorProblems.lean` | canonical primitive-recursive `M₉(2)` instance and every zero-padded dimension |
| `Undecidability/Problems.lean` | encoded source and target decision predicates |

## Principal Declarations

| Claim | Lean declaration |
| --- | --- |
| History equation implies halting | `tagHaltsFrom_of_history` |
| Terminal equality forces deletion blocks | `tileHistory_of_terminal_match` |
| Four-tile equality iff tag halting | `terminal_match_iff_tagHaltsFrom` |
| Corrected five-pair PCP iff tag halting | `nearyPCP_solvable_iff_tagHaltsFrom` |
| Primitive solutions end in tile five | `nearyPCP_primitive_terminal` |
| Four-generator GPCP iff tag halting | `nearyGPCP_solvable_iff_tagHaltsFrom` |
| Nonempty-witness GPCP iff tag halting | `nearyGPCPPlus_solvable_iff_tagHaltsFrom` |
| Five integer matrices mortal iff tag halting | `nearyMortalityFamilyInt_mortal_iff_tagHaltsFrom` |
| Arithmetic-envelope specialization | `NearyArithmeticEnvelope.mortality_iff_halts` |
| Four ordinary matrices are nonsingular and triangular | `nearyMortality_ordinary_det_ne_zero`, `nearyMortality_ordinary_upperTriangular` |
| Exceptional matrix is nonzero and rank one | `nearyMortality_terminal_ne_zero`, `nearyMortality_terminal_rank_eq_one` |
| Fixed data boundaries fold into one rank-one separator with a complete mortality converse | `mortal_boundaryOuter_iff` |
| The four-dimensional left--right coefficient is the determinant of two first columns | `SchottkyPunctuation.equalityCoefficient` |
| Unimodular pairs give multiplicative unimodular left--right actions | `SchottkyPunctuation.leftRight_mul`, `SchottkyPunctuation.leftRight_det` |
| Exact nonerasing Neary role macros require four letters | `ExactNearyMacroFactorization.four_le_card` |
| Exact Neary role macros require four letters even with erasure | `TernaryClosedBlockNoGo.ExactErasingMacroFactorization.four_le_card` |
| Stationary closed-block residuals obey the two discrete case splits | `TernaryClosedBlockNoGo.commonLowerDeletion_cases`, `TernaryClosedBlockNoGo.upperResidualShift_cases` |
| Exact stroke terminal matching is equivalent to `consumed·b=c·produced` | `TernaryClosedBlockNoGo.tileHistory_terminal_match_iff_block_semantics` |
| A positive morphism cannot contribute one lower letter per block across a width-at-least-two upper pulse | `TernaryClosedBlockNoGo.no_fractional_lower_contribution` |
| Scalar-weighted binary-face factorizations have proportional right quotients | `NearyCrossRatioNoGo.factorizedFace_has_proportional_rightQuotients` |
| None of the three pairings of the ordinary Neary roles has proportional right quotients | `NearyCrossRatioNoGo.ruleErase_rightQuotients_not_proportional`, `NearyCrossRatioNoGo.rulesErasers_rightQuotients_not_proportional`, `NearyCrossRatioNoGo.crossed_rightQuotients_not_proportional` |
| The positional three-phase cube exactly realizes all four ordinary roles | `ThreePhaseBinaryNoGo.blockMatrix_ruleB`, `ThreePhaseBinaryNoGo.blockMatrix_ruleC`, `ThreePhaseBinaryNoGo.blockMatrix_eraseB`, `ThreePhaseBinaryNoGo.blockMatrix_eraseC` |
| The expanded three-phase cube has a false terminal witness on a certified nonhalting source | `ThreePhaseBinaryNoGo.poison_false_positive` |
| Equality after arbitrary continuations forces prefix comparability | `WordDiscrepancy.prefixComparable_of_append_eq` |
| An internal free-monoid mismatch cannot be repaired by continuations | `WordDiscrepancy.mismatch_persists` |
| Signed prefix discrepancies obey the exact four transition laws and two terminal tests | `WordDiscrepancy.positive_positive_transition`, `WordDiscrepancy.positive_negative_transition`, `WordDiscrepancy.negative_negative_transition`, `WordDiscrepancy.negative_positive_transition`, `WordDiscrepancy.positive_terminal`, `WordDiscrepancy.negative_terminal` |
| A guarded priority-affine translation is exactly one debit, nested zero test, and credit macro | `PriorityAffineResidual.guardedTranslation_iff_nestedZeroMacro` |
| Nested initial-segment zero tests are monotone in their priority cut | `PriorityAffineResidual.nestedZero_mono` |
| A forward destructive fanout is exactly a VASS drain loop followed by the next nested zero test | `PriorityTriangularResidual.drainTransfer_iff_exitIteration` |
| The nested exit fixes the drain count and natural semantics forbids overdrain | `PriorityTriangularResidual.drainIteration_exit_steps`, `PriorityTriangularResidual.drainIteration_steps_le` |
| Unbounded reset is not a finite union of fixed translations | `PriorityTriangularResidual.reset_not_finite_translation_union` |
| Every loopless functional graph on three phases has one three-cycle or a two-cycle with feeder | `FunctionalPhaseNoGo.exists_routeShape` |
| Every positive functional three-phase quotient induces a strictly positive one-sided symbol drift | `FunctionalPhaseNoGo.exists_positive_symbolWeight_oneSided` |
| Local positive transfers force the corresponding two- and three-cycle product inequalities | `FunctionalPhaseNoGo.twoCycle_product_le`, `FunctionalPhaseNoGo.twoCycle_product_ge`, `FunctionalPhaseNoGo.threeCycle_product_le`, `FunctionalPhaseNoGo.threeCycle_product_ge` |
| The forked two-cycle has both strict drift signs under every positive weighting | `FunctionalPhaseNoGo.forkDrift_mixed`, `FunctionalPhaseNoGo.forkDrift_not_oneSided` |
| Opposite drifts in an additive exponent relation force a positive diagonal edge | `FunctionalPhaseNoGo.IsAdditiveRelation.exists_positive_diagonal_of_mixed` |
| The canonical complete fork sweep obeys its exact linear equations, bounds, residue law, symmetry, and descent | `FunctionalPhaseNoGo.forkSweep_iff_linear`, `FunctionalPhaseNoGo.forkSweep_bounds_mod`, `FunctionalPhaseNoGo.forkSweep_three_dvd_iff`, `FunctionalPhaseNoGo.forkSweep_symm`, `FunctionalPhaseNoGo.forkSweep_double_to_self`, `FunctionalPhaseNoGo.forkSweep_odd_descent` |
| Endpoint prefix forcing makes the aggregate boundary equation equivalent to lawful traced execution | `EndpointPrefixCompiler.endpointEquation_iff_derivesAlong` |
| A locally head-separated output makes every endpoint witness a lawful trace | `EndpointPrefixCompiler.endpointEquation_iff_derivesAlong_of_headSeparated`, `EndpointPrefixCompiler.endpointPrefixForcing_of_headSeparated` |
| The unrestricted endpoint telescope has an explicit false underflow witness | `EndpointPrefixCompiler.underflow_endpointEquation`, `EndpointPrefixCompiler.underflow_not_derivesAlong` |
| Every nonnegative corrected-drift prefix stays within its terminal budget | `EndpointPrefixCompiler.nonnegative_prefix_budget` |
| A nonsingular finite Hankel section lower-bounds every exact realization | `finiteHankel_card_le` |
| Exact diagonal two-channel bridges pay two additional states | `exactDiagonalTwoChannel_card_lower_bound` |
| A split finite-rank binary pair is mortal exactly when one return product vanishes | `ReturnFamily.pairGenerator_isMortal_iff` |
| Finite return block-Hankel sections factor through every exact ambient realization | `ReturnFamily.finiteReturnHankel_factor`, `ReturnFamily.returnHankel_card_le` |
| A pure-cubic split pair is mortal exactly when its three residue returns are mortal | `CubicReturn.pairGenerator_isMortal_iff_residue` |
| Both reverse-compiler scalars of the pure one-singular cubic normal form equal `μ⁻¹` | `CubicReturn.pureOneSingular_reverseEdgeScalars` |
| One non-pure rank-two physical family aligns the actual singular endpoints through selected wait one | `CubicReturn.NonPure.terminalCut_rank`, `CubicReturn.NonPure.terminal_zero` |
| A second non-pure family avoids the kernel on every selected word but has an exact zero made only from strictly unselected positive waits | `CubicReturn.NonPure.falseWaitCut_rank`, `CubicReturn.NonPure.selected_lower_ne_zero`, `CubicReturn.NonPure.falseWaitWord_strictly_unselected`, `CubicReturn.NonPure.falseWait_zero` |
| A split finite-rank family is mortal exactly when one constrained edge path vanishes | `EdgeCompression.isMortal_iff_exists_edgeProduct_eq_zero` |
| Every compatible two-plane edge square is realized by two rank-two generators | `TwoPlaneEdges.output_mul_input`, `TwoPlaneEdges.generator_rank` |
| Generic projective incidence compiles to two rank-two `3 × 3` generators | `ReverseEdge.isMortal_adaptedGenerator_iff`, `ReverseEdge.adaptedGenerator_rank` |
| Genericity is avoidance of two exact source rays | `ProjectiveIncidence.generic_iff_sourcePoint_not_mem_badSources` |
| At most two source rays are bad in both orientations, and their two transitions exit together | `ProjectiveIncidence.commonBadSources_card_le_two`, `ProjectiveIncidence.commonBadSources_two_transition_iff` |
| Every generic PI₂ instance scales to `α=β=1` without changing its word-zero language | `ProjectiveIncidence.exists_unitNormalized` |
| The inverse predecessor language is exactly shortcut-Collatz reachability | `ProjectiveCollatz.reachesOne_iff_shortcutCollatz` |
| Every malformed Collatz predecessor word remains nonintegral by negative 3-adic valuation | `ProjectiveCollatz.predecessorState_reaches_or_negative` |
| Every nonzero shortcut-Collatz target reduces exactly to normalized GPI₂ | `ProjectiveCollatz.normalizedScalars`, `ProjectiveCollatz.exists_normalizedIncidence_zero_iff` |
| In a finite group, positive monoid closure of a group-generating set is the whole group | `FinitePositiveImage.Submonoid.inv_mem_of_finite`, `FinitePositiveImage.mclosure_eq_top_of_group_closure_eq_top` |
| A free rational shear orbit with trivial source stabilizer misses `[10:13]`, while a positive shear word reaches it projectively modulo every positive integer | `CongruenceBlindOrbit.shearRepresentation_injective`, `CongruenceBlindOrbit.sourcePoint_stabilizer_trivial`, `CongruenceBlindOrbit.targetPoint_not_reachable`, `CongruenceBlindOrbit.exists_positiveBridgeWord_modular_hit` |
| The same free orbit is disjoint from the complete target-matrix coset of the source stabilizer, while modulo every integer prime to nineteen a positive shear word equals that determinant-one target matrix carrying `[1:1]` to `[7:10]` | `CongruenceBlindOrbit.shearRepresentation_ne_profiniteTarget_mul_stabilizer`, `CongruenceBlindOrbit.profiniteTargetPoint_not_reachable`, `CongruenceBlindOrbit.exists_positiveProfiniteBridgeWord_modular_eq`, `CongruenceBlindOrbit.profiniteTargetMatrix_det`, `CongruenceBlindOrbit.profiniteTargetMatrix_mulVec_source` |
| A nonzero step-three shear across the opposite dominance chamber doubles integral pair height and bounds its exponent by the output height | `ShearEuclidean.shearPair_doubles_height`, `ShearEuclidean.shearPair_exponent_natAbs_le_height` |
| Reduced shear syntax equals its literal determinant-one matrix action and preserves coprimality of integral pairs | `ShearEuclidean.reducedMatrixProduct_mulVec_pairVector`, `ShearEuclidean.reducedMatrixProduct_det`, `ShearEuclidean.reducedPairAction_isCoprime` |
| A projective hit from `[1:1]` on a primitive target of height `H` has `2^k≤H` syllables and every signed exponent bounded by `H` | `ShearEuclidean.coprime_pairs_eq_or_neg_of_cross_eq`, `ShearEuclidean.finite_search_bounds_of_projective_hit` |
| The dilation `D(z)=5z` and transverse parabolic `U(z)=(-2z+3)/(-3z+4)` act by strict ping-pong, making the source `[9:4]` stabilizer trivial and their free-product representation faithful | `TransverseDilationOrbit.source_outside_chambers`, `TransverseDilationOrbit.sourcePoint_stabilizer_trivial`, `TransverseDilationOrbit.representation_injective` |
| The nonidentity positive word `UD` fixes `[3:5]`, so that target is outside the source orbit and the represented subgroup misses its transporter coset both at `[9:4]` and in standard `Stab(∞)` coordinates | `TransverseDilationOrbit.targetCycleWord_fixes_target`, `TransverseDilationOrbit.targetCycleWord_ne_one`, `TransverseDilationOrbit.targetPoint_not_reachable`, `TransverseDilationOrbit.represented_targetCoset_disjoint`, `TransverseDilationOrbit.infinityRepresentation_ne_target_mul_stabilizer` |
| Chamber-directed inverse stripping follows the exact projective cycle `[3:5]→3→[3:5]` on coprime pairs of heights `5→3→5` | `TransverseDilationOrbit.targetPoint_mem_transverseChamber`, `TransverseDilationOrbit.inverseReduction_period_two`, `TransverseDilationOrbit.returnPoint_mem_dilationChamber`, `TransverseDilationOrbit.recurrentPairs_coprime`, `TransverseDilationOrbit.inverseReduction_height_cycle` |
| The promised-empty target `[11:25]` has trivial stabilizer, yet unguided inverse dilation follows distinct primitive pairs `(11,5^(n+2))` whose exact heights tend to infinity | `TransverseDilationOrbit.falseRayTarget_not_reachable`, `TransverseDilationOrbit.representation_ne_falseRayTarget_mul_stabilizer`, `TransverseDilationOrbit.falseRayTarget_stabilizer_trivial`, `TransverseDilationOrbit.falseRayPrefix_injective`, `TransverseDilationOrbit.falseRayPrefix_realizes_primitive`, `TransverseDilationOrbit.falseRayPair_height`, `TransverseDilationOrbit.falseRayPair_height_tendsto_atTop` |
| Every bounded primitive-height orbit of pairwise distinct group prefixes contains a nonidentity quotient fixing the target; trivial target stabilizer therefore forces unbounded height | `InverseOrbitRecurrence.primitivePairBox_finite`, `InverseOrbitRecurrence.exists_nontrivial_stabilizer_of_orbit_collision`, `InverseOrbitRecurrence.exists_nontrivial_stabilizer_of_bounded_primitive_orbit`, `InverseOrbitRecurrence.primitiveHeight_unbounded_of_stabilizer_trivial` |
| Among `(2H+1)²+1` distinct prefixes, primitive height at most `H` forces a nonidentity target stabilizer; a trivial stabilizer forces finite-window escape above `H` | `InverseOrbitRecurrence.integralPairCube_card`, `InverseOrbitRecurrence.mem_integralPairCube_of_pairHeight_le`, `InverseOrbitRecurrence.exists_nontrivial_stabilizer_of_bounded_prefix_window`, `InverseOrbitRecurrence.bounded_prefix_window_escape_of_stabilizer_trivial` |
| Under trivial source stabilizer, a nonidentity target stabilizer forbids every transporter; a finite prefix window either escapes above `H` or certifies target nonreachability | `InverseOrbitRecurrence.target_unreachable_of_source_stabilizer_trivial`, `InverseOrbitRecurrence.target_unreachable_of_bounded_prefix_window`, `InverseOrbitRecurrence.height_escape_or_target_unreachable` |
| At a trivial-stabilizer target, `N` distinct prefixes bounded by primitive height `H` satisfy `N≤(2H+1)²`; if the square is smaller than `N`, some state exceeds `H` | `InverseOrbitRecurrence.target_stabilizer_trivial_of_reachable_from_trivial_source`, `InverseOrbitRecurrence.prefix_count_le_height_square_of_stabilizer_trivial`, `InverseOrbitRecurrence.exists_height_gt_of_square_lt_prefix_count` |
| Along an injective-prefix orbit at a trivial-stabilizer target, every bounded-height index sublevel is finite and primitive height tends to infinity | `InverseOrbitRecurrence.primitiveState_injective_of_stabilizer_trivial`, `InverseOrbitRecurrence.lowHeightIndices_finite_of_stabilizer_trivial`, `InverseOrbitRecurrence.primitiveHeight_tendsto_atTop_of_stabilizer_trivial` |
| Rational affine group hits are exact modulo the translation kernel; a trivial kernel forces one common fixed point | `AffineGroupOrbit.exists_exact_hit_iff_exists_hit_mod_translationKernel`, `AffineGroupOrbit.commute_of_translationKernel_eq_bot`, `AffineGroupOrbit.act_fixedPoint_of_translationKernel_eq_bot` |
| The raw mixed-prime affine action has a published relation at length 27, an infinite distinct equal-map family at every odd length from 29, and three independent relations at length 30 | `MixedPrimeKernel.cassaigne_ne`, `MixedPrimeKernel.wordAction_cassaigne`, `MixedPrimeKernel.kernelOddFamily_length`, `MixedPrimeKernel.kernelOddFamily_ne`, `MixedPrimeKernel.wordAction_kernelOddFamily`, `MixedPrimeKernel.kernel30_ne`, `MixedPrimeKernel.wordAction_kernel30a`, `MixedPrimeKernel.wordAction_kernel30b`, `MixedPrimeKernel.wordAction_kernel30c` |
| Every odd-family relation is an exact homogeneous matrix relation preserved by arbitrary independent generator scaling, so nonzero unit normalization cannot restore freeness | `MixedPrimeNormalization.kernelOddFamily_count`, `MixedPrimeNormalization.kernelOddFamily_perm`, `MixedPrimeNormalization.scaledAffineGenerator_isUnit`, `MixedPrimeNormalization.wordProduct_scaledAffineGenerator_kernelOddFamily`, `MixedPrimeNormalization.scaledAffineGenerator_not_injective` |
| In any group-valued interpretation, the first two odd-family instances force the whole family by conjugate commutation | `MixedPrimeNormalization.groupPump_eq_of_zero_one`, `MixedPrimeNormalization.wordProduct_kernelOddFamily_of_zero_one` |
| Every nonempty critical-shell wait schedule has a rational periodic `5`-unit at every cyclic phase | `PeriodicShell.shellPeriodicCycle` |
| Repeating a fixed shell schedule subtracts its length from the `5`-adic displacement valuation each period, bounding legal repetition away from its unique periodic point | `PeriodicShell.shellRun_repeat_sub_periodicPoint_value`, `PeriodicShell.shellRun_repeat_unit_bound` |
| A critical-shell step obeys exact `2`/`3` cancellation walls; simultaneous-unit output bounds the wait, and simultaneous negative debt rises by one | `PeriodicShell.shellStep_hasValue_two_of_negative`, `PeriodicShell.shellStep_unit_two_of_positive`, `PeriodicShell.shellStep_hasValue_three_of_negative`, `PeriodicShell.shellStep_unit_three_of_positive`, `PeriodicShell.shellStep_two_three_sum_of_both_negative`, `PeriodicShell.wait_mem_two_three_unit_interval` |
| Every shell wait has exact two- and three-adic walls; away from equality, the lower valuation survives and the upper valuation resets to zero | `MixedPrimeDebt.shellStep_two_belowWall`, `MixedPrimeDebt.shellStep_two_aboveWall`, `MixedPrimeDebt.shellStep_three_belowWall`, `MixedPrimeDebt.shellStep_three_aboveWall` |
| Every negative-depth target has a complete pairwise-distinct predecessor fan indexed by `0,…,d`; a `5`-unit target carrier makes every predecessor state a `5`-unit | `MixedPrimeDebt.shellStep_debtState_eq_iff`, `MixedPrimeDebt.debtState_fiveUnit`, `MixedPrimeDebt.debtPredecessor_fan`, `MixedPrimeDebt.debtPredecessor_state_injective` |
| Arbitrary uninterrupted debt schedules obey their exact carrier recurrence and Łukasiewicz depth balance | `MixedPrimeDebt.shellRun_debtSafe`, `MixedPrimeDebt.debtRunDepth_balance` |
| Same-length debt bridges with common endpoint depths have one slope, so a collision at one source is a global affine relation | `MixedPrimeDebt.debtSafe_sameLength_collision_global` |
| Unequal nonempty shell schedules have one explicit collision source, which is automatically a `5`-adic unit; target acceptance is exactly a determinant-valuation condition; both three-adic carrier orientations occur at shell-legal cross-length collisions | `MixedPrimeDebt.collisionSource_eq_of_shellRun_eq`, `MixedPrimeDebt.collisionSource_fiveUnit`, `MixedPrimeDebt.collisionTarget_fiveUnit_iff`, `MixedPrimeDebt.positiveOrientation_crossLengthCollision`, `MixedPrimeDebt.negativeOrientation_crossLengthCollision` |
| Adjacent-length debt bridges between common depths have slope ratio `2/5`; target acceptance is exactly cancellation of their cleared offsets to the shorter length and is not automatic | `MixedPrimeDebt.shellOffset_cons`, `MixedPrimeDebt.adjacentDebtBridge_slope`, `MixedPrimeDebt.adjacentDebtBridge_collisionTarget_fiveUnit_iff`, `MixedPrimeDebt.adjacentDebtBridge_targetOvercancellation` |
| The fixed source `43/24` supports an exact adjacent-length collision family at every terminal wait; its targets lie on the complementary two-adic pole, are pairwise distinct, admit an explicit fixed-target membership test, and are accepted whenever the wait is divisible by ten | `MixedPrimeDebt.fixedSourceAdjacentFamily`, `MixedPrimeDebt.fixedSourceAdjacentFamily_target_injective`, `MixedPrimeDebt.fixedSourceAdjacentFamily_targetPole`, `MixedPrimeDebt.fixedSourceAdjacentFamily_target_exists_iff`, `MixedPrimeDebt.fixedSourceAdjacentFamily_ten_mul_numerator_mod`, `MixedPrimeDebt.fixedSourceAdjacentFamily_ten_mul_numerator`, `MixedPrimeDebt.fixedSourceAdjacentFamily_ten_mul_accepted` |
| Every next block from the accepted fixed-source collision ray is a forced valuation-minus-one exit; its surface is injective with a two-candidate target test, and target valuation reduces its full continuation cone to one fixed translated-letter count | `MixedPrimeDebt.fixedSourceAdjacentExitTarget_fiveNegative`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_displacement`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_displacement_twoValue`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_tail_fiveNegative`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_exists_iff`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_injective`, `MixedPrimeDebt.fixedSourceAdjacentContinuationSchedule_run`, `MixedPrimeDebt.fixedSourceAdjacentExitTarget_tail_length`, `MixedPrimeDebt.fixedSourceAdjacentContinuation_exists_iff_lengthCandidate`, `MixedPrimeDebt.fixedSourceAdjacentContinuation_translate_count` |
| Every critical-shell exit is zero, valuation-minus-one, or positive; every nonempty suffix to a fixed target has one of two target-derived lengths | `MixedPrimeDebt.shellStep_fiveUnit_exit_cases`, `MixedPrimeDebt.shellRun_fiveUnit_exit_nonempty_tail_value_cases`, `MixedPrimeDebt.shellRun_fiveUnit_exit_nonempty_tail_length_cases` |
| Every shell schedule preserves `[1/5,1/2]`; an exterior target obeys a zero-wait extremal envelope and has an explicit computable schedule-length bound | `MixedPrimeDebt.shellRun_mem_realTrap`, `MixedPrimeDebt.shellRun_above_half_envelope`, `MixedPrimeDebt.shellRun_above_half_length_lt_bound`, `MixedPrimeDebt.shellRun_below_one_fifth_envelope`, `MixedPrimeDebt.shellRun_below_one_fifth_length_lt_bound` |
| Every rational `5`-adic unit target in `(1/5,1/2]` has guarded rational predecessor schedules of every prescribed block length | `MixedPrimeDebt.exists_shellStep_realTrap_predecessor`, `MixedPrimeDebt.exists_shellStep_realTrap_unit_predecessor`, `MixedPrimeDebt.exists_shellRun_realTrap_unit_predecessor_of_length` |
| Every real-trap target has a computable sharp three-wait predecessor window, reducing fixed-source one-step reachability to three equalities | `MixedPrimeDebt.shellStep_realTrap_wait_window`, `MixedPrimeDebt.exists_shellStep_realTrap_iff_three_candidates`, `MixedPrimeDebt.shellStep_realTrap_wait_window_sharp` |
| Every fixed real-trap source has its complete one-step orbit on one normalized-mantissa ray; target depth leaves one exact candidate | `MixedPrimeDebt.shellStep_realTrap_upperRay`, `MixedPrimeDebt.shellStep_realTrap_middleRay`, `MixedPrimeDebt.shellStep_realTrap_lowerRay`, `MixedPrimeDebt.exists_shellStep_realTrap_upper_iff_candidate`, `MixedPrimeDebt.exists_shellStep_realTrap_middle_iff_candidate`, `MixedPrimeDebt.exists_shellStep_realTrap_lower_iff_candidate` |
| Every reduced-denominator exponent away from `2`, `3`, and `5` is invariant through arbitrary shell execution, including first exits | `MixedPrimeDebt.shellRun_spectatorDenominator`, `MixedPrimeDebt.shellRun_spectatorDenominator_of_ne_active`, `MixedPrimeDebt.shellRun_ne_of_spectatorDenominator_ne` |
| At every `5`-adic unit source, one-step shell acceptance depends only on the wait modulo ten; a fixed length-`ℓ` tail has period `2·5^(ℓ+1)`, lowering the precision exponent by one fails at an explicit unit zero preimage, and every fixed modulus identifies opposite guard outcomes at some depth | `MixedPrimeDebt.shellStep_fiveUnit_add_ten_iff`, `MixedPrimeDebt.shellStep_fiveUnit_add_ten_mul_iff`, `MixedPrimeDebt.shellStep_fiveUnit_iff_mod_ten`, `MixedPrimeDebt.shellRun_tail_fiveUnit_add_precisionPeriod_iff`, `MixedPrimeDebt.shellRun_tail_fiveUnit_add_precisionPeriod_mul_iff`, `MixedPrimeDebt.shellRun_tail_fiveUnit_iff_mod_precisionPeriod`, `MixedPrimeDebt.shellRun_shellZeroPreimage`, `MixedPrimeDebt.shellZeroPreimage_fiveUnit`, `MixedPrimeDebt.shellRun_tail_precisionPeriod_sharp`, `MixedPrimeDebt.shellRun_fixedModulus_sharp` |
| Raising a normalized target depth and the final wait by the same amount preserves equality; above depth one, nonempty source reachability is depth-independent and guarded reachability reduces to the twelve canonical depth classes `0,…,11` while retaining exact mantissa | `MixedPrimeDebt.shellStep_realTrapBandPoint_shift_iff`, `MixedPrimeDebt.exists_nonempty_shellRun_realTrapBandPoint_shift_iff`, `MixedPrimeDebt.realTrapBandPoint_fiveUnit_add_ten_mul_iff`, `MixedPrimeDebt.exists_guarded_shellRun_realTrapBandPoint_add_ten_mul_iff`, `MixedPrimeDebt.realTrapDepthRepresentative_decomposition`, `MixedPrimeDebt.exists_guarded_shellRun_realTrapBandPoint_representative_iff` |
| Every normalized target has at most three exact interval-separated predecessor candidates; on the sole unbounded branch, inherited-denominator cancellation is `gcd(10a−9b,b)=gcd(2,b)` and only the wall `b=2c` exposes the secondary residual `5a−9c` | `MixedPrimeDebt.shellStep_realTrapBandPoint_iff_three_predecessors`, `MixedPrimeDebt.lowerCenteredNumerator_gcd`, `MixedPrimeDebt.lowerCenteredNumerator_twoValue_of_oddDenominator`, `MixedPrimeDebt.lowerCenteredNumerator_twoValue_of_four_dvd_denominator`, `MixedPrimeDebt.lowerCenteredNumerator_twoValue_of_exactlyOne_denominator`, `MixedPrimeDebt.lowerNormalizedMantissa_twoValue`, `MixedPrimeDebt.lowerNormalizedMantissa_threeValue`, `MixedPrimeDebt.lowerNormalizedMantissa_twoValue_of_exactlyOne_denominator` |
| Every sufficiently deep normalized source band occurs on the deepest real-trap predecessor branch; a period-fifty subfamily preserves both endpoint unit guards at unbounded depth, is fed from the fixed source `2/9`, has exact two-/three-adic values, and has distinct targets | `MixedPrimeDebt.realTrapMaxPredecessorWait_bandPoint`, `MixedPrimeDebt.shellStep_realTrap_poleBranch_full`, `MixedPrimeDebt.shellStep_realTrap_guardedPoleReset`, `MixedPrimeDebt.shellStep_realTrap_guardedPoleFeed`, `MixedPrimeDebt.shellStep_realTrap_guardedPoleFeed_target_injective`, `MixedPrimeDebt.shellStep_realTrap_guardedPoleReset_twoThreeValues`, `MixedPrimeDebt.shellStep_realTrap_guardedPoleReset_target_injective` |
| Shell phases are all units exactly when the final output is a unit | `PeriodicShell.shellPrefixesUnit_iff` |
| Raw words and shell schedules are conjugate, and every boundary-shifted benchmark schedule is one contextual raw rule | `PeriodicShell.shellRun_eq_wordAction`, `PeriodicShell.shellRawWord_benchmarkRelationShiftLeft`, `PeriodicShell.shellRawWord_benchmarkRelationShiftRight`, `PeriodicShell.shellRun_benchmarkRelationShift` |
| Two distinct length-thirteen benchmark schedules induce the same affine map, preserve all guards in every context, and share a rational all-unit cycle | `PeriodicShell.benchmarkRelation_ne`, `PeriodicShell.shellRun_benchmarkRelationContext`, `PeriodicShell.benchmarkRelationContextGuard`, `PeriodicShell.benchmarkRelationCycle` |
| A compatible one-loop edge square is mortal exactly at loop nilpotence or intrinsic generic incidence | `RankTwoPunctuation.exists_pathProduct_eq_zero_iff_selfBridge_or_incidence` |
| ReturnSquare physical mortality is exactly positive-return scalar bridge zero | `ReturnSquare.physical_isMortal_iff_positiveBridge` |
| Every nonresonant ReturnSquare zero uses at least three positive returns | `ReturnSquare.positiveBridge_zero_shape` |
| Nonnegative and outer-negative ReturnSquare parameters are immortal | `ReturnSquare.not_physical_isMortal_of_nonneg`, `ReturnSquare.not_physical_isMortal_of_beyond_negative_wall` |
| Bang–Zsigmondy holds above exponent two, except for `2⁶−1` | `exists_primitivePrimeDivisor` |
| Prime-power ReturnSquare is mortal exactly at one-return resonances | `ReturnSquare.physical_isMortal_primePower_iff` |
| Every positive valuation of a composite-base ReturnSquare bridge zero equals the corresponding base valuation times one common proper-tail exponent | `ReturnSquare.positiveBridge_zero_positive_valuation_eq_tail`, `ReturnSquare.positiveBridge_zero_positive_valuations_cross_mul` |
| Every denominator-prime valuation wall has one exact normalized residue transition; arbitrary even scales realize the numerator and critical walls in one nonresonant zero | `ReturnSquare.fractionPredecessor_hasValue_of_numerator_wall`, `ReturnSquare.fractionPredecessor_hasValue_of_equalScale_residue`, `ReturnSquare.fractionPredecessor_hasValue_of_denominatorScale_residue`, `ReturnSquare.fractionPredecessor_hasValue_of_critical_scale_wall`, `ReturnSquare.evenScales_threeFourths_wall_fracture` |
| Every mortal fraction reduces to `1` where the base reduces to `1`, and to `±1` where the base reduces to `−1` | `ReturnSquare.isMortal_forces_fraction_modEq_one`, `ReturnSquare.isMortal_forces_fraction_modEq_neg_one` |
| Consecutive exact geometric denominator centers double their exponent into a one-return resonance; a reduced fixed-ray quotient excludes the zero critical residue | `ReturnSquare.fractionPredecessorChain_centerScales_terminal_ratio`, `ReturnSquare.fractionCriticalResidue_geometric_ne_zero_of_mortal` |
| A zero equal-scale residue cannot enter a denominator center at an odd exponent in a reduced odd signed-ray quotient | `ReturnSquare.not_fractionPredecessor_equalScale_zero_then_odd_center_of_mortal` |
| A positive base-prime valuation fixes a finite weighted adjugate tail before one exact geometric-ray incidence | `ReturnSquare.positiveBridge_fraction_cons_zero_iff_tailAdjugate`, `ReturnSquare.positiveBridge_fraction_zero_positive_valuation_tail_certificate` |
| Total divisibility of an arbitrary scale alphabet does not force ReturnSquare resonance-only roots | `ReturnSquare.divisibilityChain_twentyFive_twentySeven_zero` |
| Literal reversible-stack returns require at least four exact states | `ReturnSquareTax.reversibleStack_card_lower_bound` |
| Three singular quadratic modes cannot exchange `t` with `κt²` | `ReturnSquareNoGo.threeMode_swap_eq_zero` |
| Two exact squaring checks collapse to blind scaling | `ReturnSquareNoGo.verifiedPush_eq_blindScale` |
| The rank-compatible parity-Jordan branch is unique and immortal modulo seven | `ReturnJordan.normalForm_unique`, `ReturnJordan.not_isMortal_generator` |
| The two-scale return pencil is minimal and has a nonresonant two-return zero | `ReturnConvert.three_le_card_of_exact_realization`, `ReturnConvert.example_zero`, `ReturnConvert.example_nonresonant` |
| The amalgamated guard rejects every illegal wait permanently | `ReturnGuard.trap_forward`, `ReturnGuard.live_step_forces_ready` |
| Three-state physical mortality is exactly deterministic guarded reachability | `ReturnGuard.physical_isMortal_iff_guardedReachable` |
| Ready cylinders have unit tails and a complete inverse transition grammar | `ReturnGuard.readyState_ready`, `ReturnGuard.ready_transition` |
| Guard steps factor through a p-adic prefix decoder and affine reciprocal residual | `ReturnGuard.shift_step`, `ReturnGuard.ready_iff_prefixDecode_isUnit`, `ReturnGuard.reciprocalResidual_affine` |
| Physical mortality is finite inverse-address membership in disjoint residual spheres | `ReturnGuard.residualBranch_wait_unique`, `ReturnGuard.physical_isMortal_iff_inverseAddress` |
| Distinct positive residual branches have no common finite fixed point | `ReturnGuard.residualFixed_exclusive` |
| The primitive-pair recurrence projectivizes to the residual step exactly | `ReturnGuard.integralStep_realizes_residualStep` |
| Cyclotomic primes either reset the reduced pair or enter its common cancellation | `ReturnGuard.integralStep_cyclotomic_reset_or_cancel` |
| A cyclotomic factor is swallowed exactly when the source pair is terminal-congruent modulo it | `ReturnGuard.integralStep_cyclotomic_cancel_iff_terminalCongruent` |
| Outside the fixed parameter support, cancellation is exactly cyclotomic terminal congruence | `ReturnGuard.integralStep_novel_cancel_iff_cyclotomic_terminalCongruent` |
| Primitive endpoint normalization collapses into one deterministic cumulative recurrence | `ReturnGuard.primitiveIntegralStep_cumulativeEndpointStep`, `ReturnGuard.CumulativeEndpointStep.target_unique`, `ReturnGuard.cumulativeNumerator_recurrence` |
| Every common divisor of a terminal scalar and angular coefficient lies in the determinant support before the final branch | `ReturnGuard.endpointTransfer_casoratian`, `ReturnGuard.terminalCommonDivisor_dvd_previousDet` |
| Every primitive endpoint reduction projectivizes to the corresponding rational guard step | `ReturnGuard.PrimitiveEndpointReduction.guardedStep_endpointState` |
| Primitive content is exactly the gcd of the drift source and the unreduced quotient; reverse content satisfies a wait-free terminal divisor law | `ReturnGuard.PrimitiveEndpointReduction.content_natAbs_eq_gcd_driftSource_prequotient`, `ReturnGuard.PrimitiveEndpointReduction.resetDefect_eq_complement_mul`, `ReturnGuard.PrimitiveEndpointReduction.complement_dvd_terminalBoundary` |
| A reverse-content divisor recurring in the next boundary outside fixed scale-reset support remains wholly reverse | `ReturnGuard.PrimitiveEndpointReduction.recurrentBoundaryDivisor_persists` |
| Outside fixed `pDL` support, a divisor enters forward content exactly at simultaneous endpoint and branch-boundary divisibility | `ReturnGuard.PrimitiveEndpointReduction.divisor_dvd_content_iff` |
| Every positive wait has an exact terminal predecessor, so backward terminal search has no wait bound | `ReturnGuard.terminalPredecessorPair_step` |
| Cumulative endpoints form a generalized continued fraction with one fixed forbidden cusp | `ReturnGuard.cumulativeCompleteQuotient_recurrence`, `ReturnGuard.cumulativeCompleteQuotient_sub_forbiddenCusp`, `ReturnGuard.cumulativeWaitForm_hasValue` |
| At critical depth two, every nondecreasing pair of waits pays an exact two-step content budget | `ReturnGuard.PrimitiveEndpointReduction.twoStep_elimination`, `ReturnGuard.PrimitiveEndpointReduction.twoStep_contentBudget` |
| Consecutive primitive reductions carry a primitive prequotient coordinate through one exact integral generalized-continuant block at every depth | `ReturnGuard.PrimitiveEndpointReduction.prequotient_coprime_denominator`, `ReturnGuard.PrimitiveEndpointReduction.twoStep_prequotient_transport` |
| Consecutive primitive reductions obey the exact generalized Jacobi shell law, whose backward map has an explicit reciprocal difference factor | `ReturnGuard.PrimitiveEndpointReduction.jacobiTail_transition`, `ReturnGuard.jacobiBackward_sub` |
| Every functional primitive endpoint stream of depth at least two with bounded positive denominators is eventually periodic | `ReturnGuard.PrimitiveEndpointReduction.nonDecreasing_waits_le`, `ReturnGuard.BoundedPrimitiveEndpointStream.wait_le`, `ReturnGuard.BoundedPrimitiveEndpointStream.eventually_periodic` |
| The critical decoder is an order-three core followed by a wait-dependent shear | `ReturnGuard.criticalDecoder_factor`, `ReturnGuard.criticalDecoderCore_cube` |
| The Smith decoder is a positive shear followed by one Gauss continuant generator | `ReturnGuard.smithRubanDecoder_continuant_cut` |
| Positive Smith decoding preserves primitivity and strictly raises primitive-pair height | `ReturnGuard.smithRubanQuotient_isCoprime`, `ReturnGuard.smithRubanQuotient_height_gain_of_pos` |
| One fixed rational basis diagonalizes every variable-wait frame gauge | `ReturnGuard.returnWaitFrameChange_diagonal` |
| Every base-coprime cancellation depth is the minimum of the terminal-defect and displacement depths | `ReturnGuard.integralStep_cancel_iff_terminalDefect_and_displacement`, `ReturnGuard.integralStep_commonFactor_padicValInt` |
| Legal waits are logarithmic in primitive height and reduced height is uniformly Lipschitz | `ReturnGuard.integralStep_wait_le_log_height`, `ReturnGuard.integralStep_reduced_height_le` |
| A large primitive cyclotomic radical forces terminality or a surviving exact-order reset | `ReturnGuard.terminalDefect_zero_or_exists_primitive_reset`, `ReturnGuard.primitiveCyclotomicRadical_le_height_of_no_reset` |
| Absent every primitive reset, the full primitive cyclotomic part divides the common reduction with all multiplicities | `ReturnGuard.primitiveCyclotomicPart_dvd_common_of_no_reset`, `ReturnGuard.primitiveCyclotomicPart_le_height_of_no_reset` |
| The swallowed primitive part pays the distinguished wait scale in the same height budget | `ReturnGuard.primitiveCyclotomicPart_mul_wait_le_height_of_no_reset` |
| Above exponent two, every index prime occurring in the cyclotomic value has valuation one | `cyclotomicValue_factorization_eq_one_of_odd_nonprimitive`, `cyclotomicValue_factorization_eq_one_of_two_nonprimitive` |
| The cyclotomic value divides the exponent times its full primitive part, which inherits the elementary totient lower bound | `ReturnGuard.cyclotomicValue_dvd_exponent_mul_primitiveCyclotomicPart`, `ReturnGuard.sub_one_pow_totient_le_exponent_mul_primitiveCyclotomicPart` |
| No-reset branches pay cyclotomic growth and the distinguished wait scale in one formal inequality | `ReturnGuard.strongPrimitivePressure_le_height_of_no_reset` |
| Exact-order quotient dynamics is periodic in the wait, and its annihilation state is exactly swallowed primitive reduction | `ReturnGuard.quotientTransfer_mod_of_primitive`, `ReturnGuard.quotientTransition_integralStep_eq_cancelled_iff` |
| A finite quotient invariant excluding annihilation and the target excludes every primitive integral execution | `ReturnGuard.no_primitiveExecution_of_quotientInvariant` |
| A primitive divisor of the drift gives a reset-automaton no-certificate whenever the center ratio avoids the base subgroup | `ReturnGuard.no_primitiveExecution_of_drift_divisor` |
| Every decoded rational execution canonically lifts step for step to primitive integral execution | `ReturnGuard.decodedStep_primitiveIntegralStep`, `ReturnGuard.decodedExecution_primitiveIntegral` |
| A safe exact-order quotient invariant certifies physical immortality | `ReturnGuard.not_physical_isMortal_of_quotientInvariant` |
| A drift-divisor subgroup-avoidance certificate is physically sound without coefficient-coprimality assumptions | `ReturnGuard.not_physical_isMortal_of_drift_divisor` |
| The zero-residue transfer annihilates every primitive terminal pair | `ReturnGuard.quotientTransition_zero_terminal_eq_cancelled`, `ReturnGuard.terminal_mem_forces_cancelled` |
| Safe quotient certificate existence is exactly cancellation unreachability from reset, which directly certifies physical immortality | `ReturnGuard.hasQuotientCertificate_iff_cancelled_unreachable`, `ReturnGuard.not_physical_isMortal_of_cancelled_unreachable` |
| Terminal exclusion is redundant in physical finite-quotient certificates | `ReturnGuard.not_physical_isMortal_of_cancellationFreeQuotient` |
| Every cancellation-free synchronized two-prime invariant projects to both single-factor certificates | `ReturnGuard.hasSynchronizedCancellationFreeInvariant_imp_components`, `ReturnGuard.hasSynchronizedCancellationFreeInvariant_imp_quotientCertificates` |
| Terminal coordinates are a fixed gauge of the primitive residual transfer, not an independent state | `ReturnGuard.endpointTransfer_mul_endpointGauge`, `ReturnGuard.terminalCoordinate_residualStep` |
| A complete endpoint word factors its determinant into base powers and full cyclotomic factors | `ReturnGuard.endpointProduct_det` |
| Every positive endpoint product modulo the distinguished prime is a scalar multiple of one fixed rank-one flag; in a normalized presentation its determinant valuation is the full schedule weight | `ReturnGuard.endpointProduct_mod_prime`, `ReturnGuard.endpointProduct_det_hasValue` |
| At the complete prime-power weight of every nonempty positive cumulative prefix from reset, the endpoint-product kernel is exactly the scalar reset line | `ReturnGuard.CumulativeEndpointExecution.endpointKernel_eq_resetLine` |
| A positive endpoint word is terminal exactly when its inverse address is reset; physical mortality is exactly existence of such a nonempty word and the terminal language is singleton-or-empty | `ReturnGuard.endpointTerminalWord_iff_inverseAddress_eq_one`, `ReturnGuard.physical_isMortal_iff_endpointTerminalWord`, `ReturnGuard.endpointTerminalWord_unique` |
| Forward and reverse primitive contents are complementary, and the whole terminal coefficient is their signed reverse-content product | `ReturnGuard.endpointAdjugate_mulVec_of_complementaryContent`, `ReturnGuard.endpointProduct_first_eq_complementProduct` |
| A prime dividing `A−L` but neither drift nor base excludes every endpoint terminal word | `ReturnGuard.not_endpointTerminalWord_of_prime_dvd_centerDifference` |
| Primitive content and wait depth share one exact Archimedean height budget | `ReturnGuard.integralStep_content_mul_height_le`, `ReturnGuard.integralStep_wait_content_le` |
| The entire part of `pᵃ−1` coprime to forward content survives in the target's reset difference | `ReturnGuard.cyclotomicComplement_dvd_targetDifference` |
| Two reduced trajectories through one branch obey an exact exterior-product conservation law | `ReturnGuard.primitiveSteps_projectivePairCross` |
| Any repeated legal factor at two checkpoints is either an exact cycle or bounded by their rational height envelopes | `ReturnGuard.sharedSchedule_exact_or_power_le_heightEnvelope` |
| Terminal-reaching guards can require two steps and their waits can either decrease or increase | `ReturnGuard.Examples.decreasingMortal_reachable`, `ReturnGuard.Examples.increasingMortal_reachable` |
| A lawful first-hit terminal word has primitive angular primes outside every coefficient and branch-cyclotomic factor | `ReturnGuard.Examples.decreasingMortal_emergentAngularPrimes` |
| One lawful guard has exactly one positive terminal word, the three-return schedule `[1,1,1]` | `ReturnGuard.Examples.threeReturn_endpointTerminalWord_iff`, `ReturnGuard.Examples.threeReturn_physical_isMortal` |
| One fixed guard has arbitrarily long off-reset legal corridors with `v=2`, exact content `−4`, and arbitrarily long rising carried and primitive Smith coordinate runs | `ReturnGuard.Examples.periodicShadow_obstruction` |
| The proposed order-breaking counterorbit has forced waits `[4,1,1,1,1]` and then enters the nonterminal trap | `ReturnGuard.Examples.orderBreaker_candidate_enters_trap` |
| Repeating the lawful period-three cycle fixes reset while accumulating an exact 13-power on a transverse rational eigenline | `ReturnGuard.Examples.cycle_endpointReductions`, `ReturnGuard.Examples.cycle_transverseReservoir` |
| Same-address reset companions do not contract stepwise, even on nonmaximal first-hit terminal steps | `ReturnGuard.Examples.resetCompanion_counterfamily` |
| The former collision ladder and period-three survivor are excluded from terminality by one-prime endpoint coefficients | `ReturnGuard.Examples.collisionLadder_no_endpointTerminalWord`, `ReturnGuard.Examples.cycle_no_endpointTerminalWord` |
| At a primitive drift divisor, a safe quotient certificate exists exactly when the center avoids the scaled base-power orbit | `ReturnGuard.hasQuotientCertificate_iff_centerPowerOrbit_avoids` |
| For nonzero center and scale, the excluded orbit is exactly the cyclic subgroup generated by the base | `ReturnGuard.mem_centerPowerOrbit_iff_centerRatio_mem_zpowers` |
| The forbidden orbit has `period` elements and exactly `factor-period` center residues certify immortality | `ReturnGuard.card_centerPowerOrbit`, `ReturnGuard.card_certifyingCenters` |
| The Boolean drift-divisor classifier decides certificate existence and emits a physical immortality theorem | `ReturnGuard.hasQuotientCertificate_iff_driftDivisorCertifies`, `ReturnGuard.not_physical_isMortal_of_driftDivisorCertifies` |
| Every nonresonant continuation descends and every infinite ready chain resonates arbitrarily late | `ReturnGuard.nonresonant_nextWait_lt`, `ReturnGuard.infinite_ready_chain_resonates` |
| Resonant nesting has normalized depth `(s−1)(a+h)` | `ReturnGuard.resonance_ready_iff` |
| No reduced rational chart realizes a nontrivial affine wait rail at infinitely many prime powers | `ReturnGuard.Rail.no_infinite_primePower_affineWait_rail` |
| The guarded return series intrinsically needs three states | `ReturnGuard.parameters_three_le_card_of_exact_realization` |
| Rational resonant survivors can have exact period three | `ReturnGuard.Examples.cycle_decoded_orbit`, `ReturnGuard.Examples.cycle_first_two_resonant` |
| The checked period-three survivor is a genuine immortal physical matrix pair | `ReturnGuard.Examples.cycle_not_physical_isMortal` |
| Every normalization factor in the checked period-three survivor lies in the fixed parameter support | `ReturnGuard.Examples.cycle_commonFactors_dvd_fixedSupport` |
| A four-ray invariant modulo eleven excludes every primitive integral terminal execution of the period-three guard | `ReturnGuard.Examples.cycle_no_primitive_integral_terminal_execution` |
| The executable drift-divisor classifier accepts the modulo-eleven period-three parameters | `ReturnGuard.Examples.cycle_driftDivisorCertifies` |
| The same modulo-eleven certificate proves physical immortality through canonical integral lifting | `ReturnGuard.Examples.cycle_not_physical_isMortal_by_quotient` |
| The non-pure cubic false-wait lower-left coefficient is an integral order-three recurrence | `CubicReturn.NonPure.falseWaitReturn_lowerLeft`, `CubicReturn.NonPure.cubicDefect_recurrence` |
| Consecutive cubic defect windows have norm one, and every zero solves `x³−xy²+y³=1` | `CubicReturn.NonPure.cubicDefectNorm_state`, `CubicReturn.NonPure.cubicDefect_zero_forces_exceptionalThue` |
| The cubic defect vanishes at waits zero, one, five, and fourteen | `CubicReturn.NonPure.cubicDefect_known_zeros` |
| One cubic defect window determines the complete false-wait return and its determinant | `CubicReturn.NonPure.falseWaitReturn_eq_state`, `CubicReturn.NonPure.falseWaitReturn_det` |
| Two exact ternary words have nontriangular factors and adjacent pairs but upper-triangular products | `CubicReturn.NonPure.nontriangular_triple_fifteen_eight_twentySix`, `CubicReturn.NonPure.nontriangular_triple_twelve_eight_thirtyThree` |
| Six exact return actions form an entry, a four-ray projective cycle, and an exit | `CubicReturn.NonPure.continuant_ray_steps`, `CubicReturn.NonPure.continuantCycleWord_mulVec` |
| Pumped continuant words are upper triangular, have length `5+4k`, and every nonempty proper suffix is nontriangular | `CubicReturn.NonPure.continuantPumpWord_lowerLeft`, `CubicReturn.NonPure.continuantPumpWord_length`, `CubicReturn.NonPure.continuantPumpWord_properSuffix_lowerLeft` |
| Upper-triangular recurrence words contain concatenation-prime members beyond every length bound | `CubicReturn.NonPure.continuantPumpWord_unbounded_concat_prime` |
| Two positive cubic-continuant macros realize a common-ratio binary radix code | `CubicReturn.NonPure.continuantRadixWord_product`, `CubicReturn.NonPure.continuantRadixGenerator_product_entries` |
| The physical radix encoding is projectively injective and every encoding is upper triangular | `CubicReturn.NonPure.continuantRadixEncoding_projectively_injective`, `CubicReturn.NonPure.continuantRadixEncoding_lowerLeft` |
| Every radix prefix extends the fixed endpoint bridge to a zero without projective bridge collisions | `CubicReturn.NonPure.continuantRadixEncoding_zero`, `CubicReturn.NonPure.continuantRadixBridge_projectively_injective` |
| Both cubic radix letters have positive physical projective inverses which pop every encoded suffix | `CubicReturn.NonPure.continuantRadixReaderWord_positive`, `CubicReturn.NonPure.continuantRadixReaderWord_pop_encoding` |
| Wrong cubic radix reads leave opposite parabolic defects and two opposite mismatches cancel | `CubicReturn.NonPure.continuantRadixReader_mismatch`, `CubicReturn.NonPure.continuantRadixReaderWord_two_mismatches` |
| Rule and erasure matrices agree on the upper-side plane | `rule_erase_agree_on_upperSide` |
| Every finite-controller letter routes its selected private channel exactly | `controllerMatrix_mulVec_controllerVector` |
| Every suffix-controlled word obeys the generic total decoder | `controllerProduct_mulVec_controllerVector` |
| Transposition gives the generic prefix-controlled decoder | `controllerVector_vecMul_transposeProduct` |
| The paired generators have their displayed coordinate normal forms | `pairedDataMatrix_eq_explicit`, `pairedToggleMatrix_eq_explicit` |
| Every compressed word realizes its decoded four-role word | `pairedProduct_mulVec_column`, `pairedCoefficient_eq_sideCoefficient` |
| Every four-role word has a compressed encoding | `decodePairedWord_surjective` |
| Three-matrix scalar zero iff the terminal equation | `paired_zero_iff_terminal_match` |
| Four integer matrices mortal iff the terminal equation | `pairedMortalityFamily_int_mortal_iff_terminal_match` |
| Canonical `M₄(4)` instance mortal iff tag halting | `nearyMortality44_mortal_iff_tagHaltsFrom` |
| Three control matrices have common first column | `nearyMortality44_control_fixes_anchor` |
| Toggle control is a permutation matrix | `nearyMortality44_toggle_eq_permMatrix` |
| Fourth matrix is nonzero and rank one | `nearyMortality44_separator_ne_zero`, `nearyMortality44_separator_rank_eq_one` |
| Paired scalar series has a nonsingular `4 × 4` Hankel section | `pairedRankHankel_det_ne_zero` |
| Every exact paired-series realization needs four states | `paired_exact_state_lower_bound`, `paired_native_state_card`, `paired_native_represents` |
| Toggle prefixing preserves the paired coefficient and can normalize any suffix to erase phase | `pairedCoefficient_toggle_cons`, `exists_erase_phase_eq_coefficient` |
| An erase-phase `c` prefix never vanishes | `pairedCoefficient_data_c_cons_ne_zero_of_erase` |
| Projectively forgetting erase-`c` excludes every paired zero, in any target dimension | `no_zero_of_erase_c_projective_identification` |
| Phase-local roles, discrepancies, quotient scale, and mixing have their displayed forms | `PhaseRigidity.localRole_eq`, `PhaseRigidity.phase_discrepancies`, `PhaseRigidity.discrepancy_quotient`, `PhaseRigidity.ruleCMixing_ne_zero` |
| The two phase commutators are one constant and one radial translation | `PhaseRigidity.erase_commutator`, `PhaseRigidity.discrepancy_commutator` |
| Every invariant two-dimensional affine pencil forgets the accumulator | `PhaseRigidity.neary_commutator_pencil_forgets_t` |
| Neary role words have an injective nonzero-digit base-five code | `historyCode_injective` |
| Every history-control word reaches its decoded code and suffix-phase sign | `historyProduct_mulVec_column`, `historyCoefficient_eq_code_sub` |
| Width three with body `bcbb` has two distinct terminal role words | `NullHistoryCounterexample.terminal_word_not_unique` |
| A minimum-length body has exactly one terminal role word | `minimalBody_terminal_word_unique`, `minimalBody_terminal_match` |
| The three-state history encoder has exactly the paired zeros on minimum-length bodies | `minimalBody_history_zero_iff_paired_zero` |
| The four integral history matrices are mortal exactly at a history-code zero | `historyMortalityFamily_int_mortal_iff_zero`, `minimalBody_historyMortality_iff_paired_zero` |
| The explicit code `92` family is mortal with decoded witness `ctbbt` | `MinimalBodyExample.terminal_code`, `MinimalBodyExample.witness_decode`, `MinimalBodyExample.mortality` |
| The mixed-radix paired-history code is injective | `TransverseHistory.code_injective` |
| Fixed transverse-kernel controls maintain that code on every raw control word | `TransverseHistory.product_mulVec_column`, `TransverseHistory.data_mulVec_eq_zero_iff` |
| The transverse controls have exactly the paired zeros on every minimum body | `TransverseHistory.coefficient_zero_iff_decode_eq`, `TransverseHistory.minimalBody_zero_iff_paired_zero` |
| No source-dependent terminal-row family extends the fixed transverse orbit to all admissible bodies | `TransverseHistory.rowCoefficient_eq`, `TransverseHistory.no_bcbc_terminal_row_section`, `TransverseHistory.no_sourceUniform_terminal_row_section` |
| A projectively involutive toggle confines every raw control orbit to six fixed linear carriers | `TransverseLineAtlas.chart_count`, `TransverseLineAtlas.reachable_mem_carrier`, `TransverseLineAtlas.reachable_mem_carrier_of_involutive` |
| Leading-toggle parity and the first data control select a canonical carrier for every raw word | `TransverseLineAtlas.wordChart`, `TransverseLineAtlas.wordProduct_mulVec_mem_wordChart` |
| Singular three-dimensional data images and all six carriers have vector dimension at most two, while boundary carriers have dimension at most one | `TransverseLineAtlas.range_finrank_le_two_of_det_zero`, `TransverseLineAtlas.boundary_carrier_finrank_le_one`, `TransverseLineAtlas.carrier_finrank_le_two` |
| A terminal row cuts each carrier in the whole carrier or a subspace of vector dimension at most one | `TransverseLineAtlas.zeroSection_eq_carrier_or_finrank_le_one`, `TransverseLineAtlas.chart_zeroSection_classification` |
| Every exact singular/projectively-involutive paired recognizer has its complete raw-control zero language on those six sections | `TransverseLineAtlas.pairedZero_iff_mem_six_zeroSections`, `TransverseLineAtlas.pairedZero_singular_sixLineAtlas` |
| Every two-state generator embeds as a singular three-state map with one common invariant plane | `TransverseLineHardCore.liftMatrix_det`, `TransverseLineHardCore.liftMatrix_mulVec_mem_plane`, `TransverseLineHardCore.liftMatrix_range_eq_plane`, `TransverseLineHardCore.data_carrier_eq_plane` |
| The plane inclusion and row extension preserve nonzero projective endpoints | `TransverseLineHardCore.liftColumn_eq_zero_iff`, `TransverseLineHardCore.liftRow_eq_zero_iff` |
| Invertible two-state generators lift to exact rank-two data maps and the identity toggle is involutive | `TransverseLineHardCore.liftMatrix_rank_eq_two`, `TransverseLineHardCore.data_rank_eq_two`, `TransverseLineHardCore.toggle_involutive` |
| Toggle erasure preserves the complete raw-word scalar coefficient in multiplication order | `TransverseLineHardCore.eraseToggles_dataWord`, `TransverseLineHardCore.wordProduct_mulVec_liftColumn`, `TransverseLineHardCore.linearCoefficient_eq` |
| Zero existence in the one-chart transverse subfamily is exactly two-generator rational incidence | `TransverseLineHardCore.coefficient_zero_iff`, `TransverseLineHardCore.exists_zero_iff` |
| The diagonal toggle has powers `diag(1,2ⁿ,3ⁿ)`, determinant six, and non-scalar square | `TransverseInfiniteAtlas.toggle_pow`, `TransverseInfiniteAtlas.toggle_det`, `TransverseInfiniteAtlas.toggle_sq_ne_smul_one` |
| Every source-parameter data map and every toggled carrier matrix has rank exactly two | `TransverseInfiniteAtlas.data_rank_eq_two`, `TransverseInfiniteAtlas.data_det`, `TransverseInfiniteAtlas.carrierMatrix_rank_eq_two` |
| The displayed plane normal annihilates each carrier, while an earlier witness survives every later normal | `TransverseInfiniteAtlas.normal_dotProduct_carrierMatrix_mulVec`, `TransverseInfiniteAtlas.normal_dotProduct_witness_ne_zero` |
| Literal raw prefixes `tⁿb` realize an injectively infinite family of carrier planes | `TransverseInfiniteAtlas.wordProduct_carrierWord`, `TransverseInfiniteAtlas.carrier_ne_of_lt`, `TransverseInfiniteAtlas.carrier_injective` |
| A row annihilating two distinct planes in the infinite carrier orbit is zero | `TransverseInfiniteAtlas.sourceWitness_mem_carrier`, `TransverseInfiniteAtlas.row_eq_zero_of_annihilates_two` |
| A nonzero row has at most one whole-carrier toggle depth | `TransverseInfiniteAtlas.annihilatesCarrier_at_most_one`, `TransverseInfiniteAtlas.wholeCarrierDepths_subsingleton` |
| The generalized-Vandermonde minor for the `2ⁿ,3ⁿ` terminal sequence is positive at every pair of positive gaps | `TransverseInfiniteAtlas.exponentialMinor_pos` |
| A nonidentity terminal exponential scalar has at most two zero depths; the identity case has every depth | `TransverseInfiniteAtlas.exponentialScalar_zeroSet_encard_le_two`, `TransverseInfiniteAtlas.exponentialScalar_zeroSet_eq_univ_iff` |
| Every fixed carrier point test inherits the all-or-at-most-two dichotomy | `TransverseInfiniteAtlas.terminalValue_eq_exponentialScalar`, `TransverseInfiniteAtlas.terminalValue_zeroSet_encard_le_two`, `TransverseInfiniteAtlas.terminalValue_zeroSet_eq_univ_iff` |
| One point test has zero set exactly `{0,1}`, and singleton acceptance can be delayed to any prescribed depth | `TransverseInfiniteAtlas.terminalValue_two_zeroSet_eq`, `TransverseInfiniteAtlas.delayedRow_terminalValue_eq_zero_iff` |
| The pole-free rational coefficient section realizes every terminal coefficient triple at every source | `TransverseInfiniteAtlas.source_sq_add_one_pos`, `TransverseInfiniteAtlas.source_sq_add_source_add_one_pos`, `TransverseInfiniteAtlas.terminalCoefficients_section`, `TransverseInfiniteAtlas.terminalCoefficients_surjective` |
| Every source-indexed target depth has an exact delayed-singleton row-column family | `TransverseInfiniteAtlas.coefficientSection_terminalValue`, `TransverseInfiniteAtlas.coefficientSection_sourceFamily_delayed_zero_iff` |
| The literal infinite-carrier generator gives the `bcbc` terminal prefix and nonterminal near-fork the same word product | `TransverseInfiniteCollision.bcbcTerminal_wordProduct_eq_nearFork` |
| No row and column repair that letter-blind collision into a `bcbc` same-zero representation | `TransverseInfiniteCollision.no_letterBlind_bcbc_sameZero` |
| The distinct-data left multiplier is invertible, preserves rank two, and separates the two data maps at every source | `TransverseSeparatedAtlas.separator_det`, `TransverseSeparatedAtlas.separator_isUnit`, `TransverseSeparatedAtlas.separatedData_rank_eq_two`, `TransverseSeparatedAtlas.separatedData_ne` |
| The distinct-data candidate retains the original infinite `tⁿb` carrier and every source-indexed delayed singleton on it | `TransverseSeparatedAtlas.wordProduct_carrierWord`, `TransverseSeparatedAtlas.linearCoefficient_carrierWord`, `TransverseSeparatedAtlas.sourceFamily_delayed_carrierWord_zero_iff` |
| Its `bcbc` terminal/near-fork product difference has the uniformly positive entry `6(2s²−5s+4)` | `TransverseSeparatedAtlas.bcbc_product_difference_entry`, `TransverseSeparatedAtlas.separation_polynomial_pos`, `TransverseSeparatedAtlas.bcbcTerminal_wordProduct_ne_nearFork` |
| The flat and nested `bcbc` fork blocks have exact two-state quotient actions with nonsingular commutator at every nonzero rational source | `TransverseSeparatedForkNoGo.planeHead_flatForkMatrix_mulVec`, `TransverseSeparatedForkNoGo.planeHead_nestedForkMatrix_mulVec`, `TransverseSeparatedForkNoGo.forkQuotient_commutator_det`, `TransverseSeparatedForkNoGo.cubicFactor_ne_zero`, `TransverseSeparatedForkNoGo.nonicFactor_ne_zero` |
| Three terminal forks force one boundary vector to vanish and hence a false zero for every nonzero source parameter, while one exact opposite-semantics collision closes source zero | `TransverseSeparatedForkNoGo.terminalForkControl_paired_zero`, `TransverseSeparatedForkNoGo.planeRow_eq_zero_or_column_eq_zero_of_irreducible_pair`, `TransverseSeparatedForkNoGo.zeroSource_wordProduct_collision`, `TransverseSeparatedForkNoGo.no_bcbc_sameZero` |
| Every exact three-state `bcbc` recognizer has a nonzero proper flat/nested-fork carrier of dimension one or two | `TerminalForkCore.forkTransition_mulVec_mem_carrier`, `TerminalForkCore.boundaryRow_dot_eq_zero_of_mem`, `TerminalForkCore.carrier_finrank_one_or_two_of_sameZero` |
| The `bcbb` null histories and complete terminal language are one exact periodic ray | `PeriodicHistory.bcbbNull_iff`, `PeriodicHistory.bcbb_terminal_match_iff` |
| The singular positional decoder obeys its all-control affine state equation | `PeriodicHistory.periodicProduct_mulVec_column`, `PeriodicHistory.periodicCoefficient_eq` |
| The `bcbb` affine section has no false zero and matches the paired zero language | `PeriodicHistory.bcbbAffine_zero_iff`, `PeriodicHistory.bcbb_periodicCoefficient_zero_iff_paired_zero` |
| Four explicit integral `bcbb` matrices are mortal exactly at a paired zero | `PeriodicHistory.bcbbIntegralSeparator_cast`, `PeriodicHistory.bcbbIntegralFamily_mortal_iff_paired_zero` |
| The `bcbc` terminal language contains injective equal-length binary forks | `BranchingHistory.bcbcForkRoles_injective`, `BranchingHistory.bcbcTerminalFork_injective`, `BranchingHistory.bcbcTerminalFork_match` |
| No affine positional row section recognizes the complete `bcbc` terminal language | `BranchingHistory.no_affine_positional_section` |
| Local fork equality and two-step erase recovery force a terminal/nonterminal `bcbc` state collision | `BranchingHistory.bcbc_terminal_nearFork`, `BranchingHistory.bcbcNearFork_state_eq_of_local_fork`, `BranchingHistory.no_bcbc_sameZero_of_local_fork` |
| The complete parametric phase-line carry family identifies the terminal prefix with its nonterminal near-fork | `BranchingHistory.phaseLine_terminal_eq_nearFork`, `BranchingHistory.no_phaseLine_bcbc_sameZero` |
| The `bcbc` null and terminal histories have the complete nested-excursion grammars | `BranchingRecognizer.bcbcNull_iff`, `BranchingRecognizer.bcbc_terminal_match_iff` |
| The reported singular recognizer obeys its exact all-control affine recurrence | `BranchingRecognizer.recognizerProduct_mulVec_delta`, `BranchingRecognizer.recognizerCoefficient_eq_guard` |
| Canonical controls decode every `bcbc` terminal history and vanish in both scalar systems | `BranchingRecognizer.terminalControl_decode`, `BranchingRecognizer.recognizerCoefficient_terminalControl`, `BranchingRecognizer.pairedCoefficient_terminalControl` |
| The `bcbcbb` terminal histories are exactly one fixed prefix followed by arbitrary equal-length binary null blocks | `MixedBranchingRecognizer.mixedNull_iff`, `MixedBranchingRecognizer.mixed_terminal_match_iff` |
| Toggle scouring gives the exact two normal spellings of each mixed terminal history | `MixedBranchingRecognizer.decode_eq_terminal_iff_scourToggles` |
| The integral mixed recognizer equals the paired zero language on every raw control word | `MixedBranchingRecognizer.recognizerCoefficient_eq_zero_iff`, `MixedBranchingRecognizer.pairedCoefficient_eq_zero_iff`, `MixedBranchingRecognizer.recognizerCoefficient_eq_zero_iff_paired` |
| Its data maps have one exact common kernel, its toggle is involutive, and no generator product is zero | `MixedBranchingRecognizer.recognizerData_mulVec_eq_zero_iff`, `MixedBranchingRecognizer.recognizerToggle_involutive`, `MixedBranchingRecognizer.recognizerProduct_ne_zero` |
| Any even persistent guard memory preserves the exact mixed-branching zero language; nonzero memory makes data `b` full-rank over `ℚ` and removes the common data kernel | `MixedBranchingPersistentGuard.guard_eq_zero_iff_recognizerGuard`, `MixedBranchingPersistentGuard.coefficient_eq_zero_iff_paired`, `MixedBranchingPersistentGuard.data_b_rank_rat`, `MixedBranchingPersistentGuard.data_b_guardAxis_ne_zero` |
| An odd two-state orbit plus one scalar gate gives an exact three-state all-word compiler iff its `c`-headed incidences equal the paired zeros | `GuardedTwoStateLift.coreState_second_odd_of_rows`, `GuardedTwoStateLift.coefficient_eq_zero_iff_gateLanguage`, `GuardedTwoStateLift.allWords_sameZero_iff_data_c_gate`, `GuardedTwoStateLift.family_sameZero_iff_data_c_gate` |
| Every block-coded mixed-prime guarded core is exact fixed-endpoint reachability and inherits the odd-coordinate invariant from an odd source denominator, pointwise and for source families | `GuardedMixedPrimeBridge.affineValue_wordProduct`, `GuardedMixedPrimeBridge.benchmarkCore_coreState_second_odd`, `GuardedMixedPrimeBridge.benchmarkCore_gate_eq_zero_iff`, `GuardedMixedPrimeBridge.benchmarkCore_allWords_sameZero_iff_endpoint`, `GuardedMixedPrimeBridge.benchmarkFamily_sameZero_iff_endpoint` |
| Exact `bcbc` suffix gating forces three pairwise distinct core matrices and, for endpoint gates, three pairwise distinct affine actions; every letterwise relabeling into the two mixed-prime letters is excluded | `GuardedMixedPrimeBridge.bcbc_gate_generators_pairwise_ne`, `GuardedMixedPrimeBridge.bcbc_macro_actions_pairwise_ne`, `GuardedMixedPrimeBridge.no_letterwise_benchmark_bcbc_gate` |
| Mixed-prime word actions are injective, nonempty words have a unique affine fixed point, and equal slope plus one common fixed point determines the complete action | `GuardedMixedPrimeFork.wordAction_injective`, `GuardedMixedPrimeFork.wordAction_sub`, `GuardedMixedPrimeFork.wordAction_fixedPoint_unique_of_ne_nil`, `GuardedMixedPrimeFork.wordAction_eq_of_common_fixedPoint_of_scale_eq` |
| Every exact `bcbc` endpoint code identifies the flat and nested fork actions, hence gives either a literal macro equation or a distinct mixed-prime kernel pair; three macros with one common affine fixed point are impossible | `GuardedMixedPrimeFork.bcbc_fork_macro_common_fixedPoint`, `GuardedMixedPrimeFork.bcbc_fork_macro_scale_eq`, `GuardedMixedPrimeFork.bcbc_fork_macro_actions_eq`, `GuardedMixedPrimeFork.bcbc_fork_macro_word_or_kernel`, `GuardedMixedPrimeFork.no_bcbc_endpoint_of_common_macro_fixedPoint` |
| Literal flat/nested equality splits into commuting data macros and forces a forbidden common fixed point; every exact code therefore supplies a distinct equal-action mixed-prime kernel pair of length `4(2|κ(b)|+|κ(c)|+|κ(toggle)|)` | `GuardedMixedPrimeFork.forkEquation_split`, `GuardedMixedPrimeFork.forkEquation_common_fixedPoint_of_actions_ne`, `GuardedMixedPrimeFork.no_bcbc_literal_fork_words`, `GuardedMixedPrimeFork.bcbc_fork_macro_kernel`, `GuardedMixedPrimeFork.bcbc_encodedFork_length` |
| Cancelling the common bijective context yields a distinct equal-action reduced pair of length `2|κ(b)|+2|κ(c)|+|κ(toggle)|`; every macro is nonempty, the data slopes and fixed points differ, and the toggle fixed point lies beyond the more contracting data fixed point, which is strictly inside `[0,5/2]` | `GuardedMixedPrimeFork.bcbc_reducedFork_genuine_kernel`, `GuardedMixedPrimeFork.bcbc_reducedFork_length`, `GuardedMixedPrimeFork.bcbc_macro_words_ne_nil`, `GuardedMixedPrimeFork.bcbc_data_macro_scales_ne`, `GuardedMixedPrimeFork.bcbc_data_macro_fixedPoints_ne`, `GuardedMixedPrimeFork.bcbc_toggle_fixedPoint_exterior`, `GuardedMixedPrimeFork.bcbc_moreContracting_fixedPoint_interior` |
| Every odd-family relation has one positive proper balanced prefix cut and one complementary balanced suffix cut | `GuardedMixedPrimeFork.kernelOddFamily_prefix_dilateCount_eq`, `GuardedMixedPrimeFork.kernelOddFamily_suffix_dilateCount_eq` |
| The seven unequal-length off-centralizer contextual cells are impossible for the odd kernel family at every depth | `GuardedMixedPrimeFork.no_kernelOddFamily_internal_internal_cut`, `GuardedMixedPrimeFork.no_kernelOddFamily_internalPrefix_comparableSuffix_cut`, `GuardedMixedPrimeFork.no_kernelOddFamily_comparablePrefix_internalSuffix_cut`, `GuardedMixedPrimeFork.no_kernelOddFamily_sameShorter_cut`, `GuardedMixedPrimeFork.no_kernelOddFamily_offCentralizer_cutCertificate` |
| In a group, a contextual equality is exactly commutation with one connector; in dimension two, every matrix power lies in `span{I,S}`, so two side-contextual word-pump seeds propagate even without invertibility | `TwoSeedPumpPropagation.group_context_eq_iff_commute`, `TwoSeedPumpPropagation.group_context_pow_eq_of_zero_one`, `TwoSeedPumpPropagation.finTwo_cayleyHamilton`, `TwoSeedPumpPropagation.finTwo_pow_mem_span_one_self`, `TwoSeedPumpPropagation.finTwo_linearContext_pow_eq_of_zero_one`, `TwoSeedPumpPropagation.wordProduct_pump_eq_of_zero_one` |
| The macros `DT,TD` have an exact mixed `2/5` radix code decoded from the left modulo two and from the right modulo five | `MixedPrimeMacroAddress.addressOffset_scaled`, `MixedPrimeMacroAddress.addressCode_cons_mod_two`, `MixedPrimeMacroAddress.addressCode_append_cast_zmod_five`, `MixedPrimeMacroAddress.addressCode_injective_of_length_eq` |
| Equality of affine actions recovers the whole binary macro address, including its length; one constant-address offset selects exactly that address | `MixedPrimeMacroAddress.expandAddress_wordAction_injective`, `MixedPrimeMacroAddress.eq_replicate_of_addressOffset_eq` |
| The seven length-31 pump families have an exact all-depth balanced-prefix census; aligned next and previous letters isolate only family-six cuts 27 and 28 | `GuardedMixedPrimeFork.PumpedKernelFamily.balancedPrefix_iff_admissible`, `GuardedMixedPrimeFork.PumpedKernelFamily.alignedNext_of_balancedPrefix`, `GuardedMixedPrimeFork.PumpedKernelFamily.alignedPrevious_of_balancedPrefix`, `GuardedMixedPrimeFork.PumpedKernelFamily.no_twoPreviousAligned_balancedPrefix` |
| Every moving internal/internal literal fork cell is impossible, while the family-six cut-27 residue is bounded by power 11 and the cut-28 right-conjugacy repair fails uniformly | `GuardedMixedPrimeFork.no_dynamicInternal_literalPumpedContextFork`, `GuardedMixedPrimeFork.SixthFamilyCutTwentySevenResidue.power_le_eleven`, `GuardedMixedPrimeFork.sixthFamily_cutTwentyEight_no_rightConjugacy`, `GuardedMixedPrimeFork.sixthFamily_weakCutTwentySeven_block_ne` |
| Evaluation at zero alone recovers an arbitrary finite `DT/TD` address: zero isolates empty, and the reduced five-adic denominator recovers every positive length | `MixedPrimeMacroComparator.five_not_dvd_addressCode`, `MixedPrimeMacroComparator.addressOffset_injective`, `MixedPrimeMacroComparator.expandAddress_at_zero_injective` |
| At equal address length, one scalar commutator value or one literal `VZUVU/UZVUV` five-factor value compares the addresses exactly for every raw toggle `Z` | `MixedPrimeMacroComparator.wordAction_addressCommutator_at_zero_eq_iff_of_length_eq`, `MixedPrimeMacroComparator.wordAction_addressFork_at_zero_eq_iff_of_length_eq` |
| The two forced endpoint-fork words cannot both be aligned addresses; coding every control by a whole address, or both data controls by equal-length addresses, is impossible | `MixedPrimeAddressForkNoGo.no_bcbc_endpoint_of_fork_address_words`, `MixedPrimeAddressForkNoGo.no_bcbc_endpoint_address_macro_code`, `MixedPrimeAddressForkNoGo.no_bcbc_endpoint_of_equalLength_address_data` |
| A common literal prefix and suffix around the two aligned address interiors cancel and cannot rescue the forced endpoint fork | `MixedPrimeAddressWrapperNoGo.no_bcbc_endpoint_of_commonContext_address_words` |
| Every genuine mixed-prime kernel pair gives prefix- and suffix-cloaked raw-distinct comparators for arbitrary addresses; the odd kernel family supplies explicit instances at every depth | `MixedPrimeKernelCloakedAddress.prefixCloakedAddress_genuineComparator`, `MixedPrimeKernelCloakedAddress.suffixCloakedAddress_genuineComparator`, `MixedPrimeKernelCloakedAddress.kernelOddFamily_prefixCloakedAddress_genuineComparator`, `MixedPrimeKernelCloakedAddress.kernelOddFamily_suffixCloakedAddress_genuineComparator` |
| Neither orientation of the odd kernel family can satisfy the physical exact-endpoint prefix-cloak equation at any pump or address depth | `MixedPrimeOddFamilyCloakNoGo.no_bcbc_endpoint_of_kernelOddFamily_prefixCloak`, `MixedPrimeOddFamilyCloakNoGo.no_bcbc_endpoint_of_kernelOddFamily_prefixCloak_reverse` |
| A mixed-prime word slope has exact two-adic/five-adic values `#D` and `#D-|w|`; equal slopes force equal raw length and Parikh vector | `MixedPrimeAddressInterleavingCollapse.wordScale_eq_length_mul_dilateCount`, `MixedPrimeAddressInterleavingCollapse.padicValRat_two_wordScale`, `MixedPrimeAddressInterleavingCollapse.padicValRat_five_wordScale`, `MixedPrimeAddressInterleavingCollapse.length_eq_and_dilateCount_eq_of_wordScale_eq` |
| Empty, `DT`, and `TD` probes split every uniform single-cut address equality into equal-action prefix and suffix pairs; a raw-distinct exact `bcbc` fork has a genuine kernel pair on one side | `MixedPrimeAddressInterleavingCollapse.piecewise_actions_eq_of_empty_false_true`, `MixedPrimeAddressInterleavingCollapse.interleavedAddress_piecewise_actions_eq`, `MixedPrimeAddressInterleavingCollapse.bcbc_interleavedAddress_exists_genuine_piece` |
| A prefix-kernel-free equal-length relation admits a uniform single-cut address equality only at the same endpoint cut on both sides | `MixedPrimeAddressInterleavingCollapse.interleavedAddress_cuts_eq_boundary_of_prefixKernelFree` |
| Any uniform single-cut comparator from the odd family uses the same endpoint cut on both relation sides, in either orientation | `MixedPrimeAddressInterleavingCollapse.kernelOddFamily_no_proper_prefix_actions_eq`, `MixedPrimeAddressInterleavingCollapse.kernelOddFamily_interleavedAddress_cuts_eq_boundary`, `MixedPrimeAddressInterleavingCollapse.kernelOddFamily_interleavedAddress_cuts_eq_boundary_reverse` |
| Five finite probes split a uniform double address insertion into three independent kernel pairs | `MixedPrimeAddressSandwich.wordAction_doubleInterleave`, `MixedPrimeAddressSandwich.doubleInterleaved_piecewise_actions_eq_of_fiveProbes`, `MixedPrimeAddressSandwich.doubleInterleavedAddress_piecewise_actions_eq` |
| Every genuine mixed-prime affine kernel pair gives an exact raw-distinct sandwich address comparator | `MixedPrimeAddressSandwich.sandwichAddress_actions_eq_iff`, `MixedPrimeAddressSandwich.sandwichAddress_genuineComparator` |
| Prefix-kernel freedom reduces aligned two-cut placement to `(0,0)`, `(0,N)`, or `(N,N)` | `MixedPrimeAddressSandwich.doubleInterleavedAddress_cuts_eq_trichotomy_of_prefixKernelFree` |
| A literal noncommuting `bcbc` sandwich requires the address shorter than both data macros together and the kernel longer than the toggle | `MixedPrimeAddressSandwich.bcbc_sandwich_address_length_lt`, `MixedPrimeAddressSandwich.bcbc_sandwich_toggle_length_lt_kernel` |
| A matrix square equal to an outer product gives the complete `SS`-free mortality grammar | `SquareRootPunctuation.isMortal_iff_exists_squareFree_zero` |
| The explicit source-uniform Neary punctuation matrix has the required square and rank two | `SquareRootPunctuation.nearySquareRoot_sq`, `SquareRootPunctuation.nearySquareRoot_rank` |
| Exact coefficient preservation on the `R_bR_b`-free subshift forces the `R_b` matrix to be a unit | `SquareRootPunctuation.ruleB_isUnit_of_exact_on_squareFree` |
| Nonzero multiplicative letter weights do not evade the square-free exact-series rigidity | `SquareRootPunctuation.ruleB_isUnit_of_weighted_exact_on_squareFree` |
| Every nondegenerate rank-one square root scales both boundary vectors by one nonzero scalar | `SquareRootPunctuation.squareRoot_boundary_eigenvectors` |
| Prefixing or suffixing an isolated square root preserves scalar vanishing | `SquareRootPunctuation.squareRoot_coefficient_cons_zero_iff`, `SquareRootPunctuation.squareRoot_coefficient_append_zero_iff` |
| Every arbitrary Neary terminal match begins with the `c`-rule role | `terminalMatch_starts_rule_c` |
| An `R_b`-prefixed role word cannot have zero native side coefficient | `SquareRootPunctuation.nearySide_ruleB_cons_ne_zero` |
| Boundary saturation refutes a proposed square-free same-zero decoder on the witness pair | `SquareRootPunctuation.no_ruleB_squareRoot_sameZero_on_boundary_pair` |
| Every reset-affine control word obeys its exact coordinate and target equation | `ResetAffineHistory.wordProduct_mulVec_column`, `ResetAffineHistory.coefficient_eq` |
| A zero and its leading toggle force the affine target to forget phase | `ResetAffineHistory.phaseWeight_eq_zero_of_toggle_pair` |
| A phase-only reset-affine target has the exact two-phase zero test | `ResetAffineHistory.exists_zero_of_left_zero_iff` |
| Every bounded target section of a finite-mode expanding affine history has finite reverse orbit | `ExpandingAffineHistory.reverseOrbit_finite`, `ClearedResetAffineHistory.reverseOrbit_finite` |
| The caged finite automaton recognizes the bounded-target language exactly | `ExpandingAffineHistory.cagedRun_eq_some`, `ExpandingAffineHistory.run_eq_of_cagedRun_eq_some` |
| Every bounded-target expanding affine history language is regular | `ExpandingAffineHistory.targetLanguage_isRegular` |
| Every whole-chart target reduces to a finite-mode regular language | `ExpandingAffineHistory.modeLanguage_isRegular` |
| Universal paired zero existence is exactly code halting and is not computable | `Undecidability.UniversalNeary.universalPairedZero_iff_codeHalts`, `Undecidability.UniversalNeary.universalPairedZero_not_computable` |
| No computable predicate has exactly the universal paired zero answers | `Undecidability.UniversalNeary.no_computable_sameZero_predicate` |
| Prefix-suffix decoding feeds the suffix phase into the left context exactly | `PairedResidual.decodeFrom_append`, `PairedResidual.suffixDecode_append` |
| Positive binary words embed in the binary free group and terminal matching is residual equality | `CancellativeRoleFraction.positiveWord_injective`, `CancellativeRoleFraction.terminal_eq_iff_residual_eq` |
| One rational conic has exactly the complete paired prefix-suffix zero support | `CancellativeRoleFraction.conicCoefficient_zero_iff_pairedCoefficient_zero` |
| Every finite paired support table has a rational realization of rank at most three | `CancellativeRoleFraction.exists_supportMatrix_rank_le_three` |
| Cancellative role fractions contain the displayed independent left and right actions | `CancellativeRoleFraction.leftSeed_eq`, `CancellativeRoleFraction.leftConjugate_eq`, `CancellativeRoleFraction.rightSeed_eq`, `CancellativeRoleFraction.rightConjugate_eq` |
| Projectively commuting invertible rational `3 × 3` matrices commute linearly | `CancellativeProjectiveRigidity.scalar_commutator_eq_one` |
| Every paired suffix and prefix residual lies in its respective one-turn chamber | `PairedInverseChamber.suffixResidual_positiveNegative`, `PairedInverseChamber.prefixResidual_negativePositive` |
| The two protected states are exact formal inverse combinations and have both sign turns | `PairedInverseChamber.leftInverseState_eq_formalCombination`, `PairedInverseChamber.rightInverseState_eq_formalCombination`, `PairedInverseChamber.leftInverseState_not_positiveNegative`, `PairedInverseChamber.rightInverseState_not_negativePositive` |
| Every positive Neary role continuation preserves both forbidden turns | `PairedInverseChamber.leftRoleContinuation_outsideChambers`, `PairedInverseChamber.rightRoleContinuation_outsideChambers` |
| Both formal inverse forward cones miss every actual suffix and phase-aware prefix residual | `PairedInverseChamber.leftRoleContinuation_ne_suffixResidual`, `PairedInverseChamber.leftRoleContinuation_ne_prefixResidual`, `PairedInverseChamber.rightRoleContinuation_ne_suffixResidual`, `PairedInverseChamber.rightRoleContinuation_ne_prefixResidual` |
| The singular positive countermodel has complete integral zero language `{t}` | `PositiveShiftCountermodel.coefficient_int_eq_zero_iff` |
| Every positive countermodel generator has rank exactly two | `PositiveShiftCountermodel.generator_rank` |
| Three reachable columns and three observable rows have nonzero determinant | `PositiveShiftCountermodel.reachableMatrix_det`, `PositiveShiftCountermodel.observableMatrix_det` |
| No positive countermodel matrix word is zero | `PositiveShiftCountermodel.wordProduct_int_ne_zero` |
| The positive `b`-shift collapses distinct reachable states and defeats backward cancellation | `PositiveShiftCountermodel.column_b_eq_bt`, `PositiveShiftCountermodel.column_nil_ne_t`, `PositiveShiftCountermodel.not_backward_cancellative` |
| A projectively full legal prepend cylinder forces its data map to be injective | `PositiveResetNoGo.injective_of_cylinder_span` |
| The two legal rule views of `qb` force the persistent collision `v_q∼v_ε` | `PositiveResetNoGo.positiveReset_collision` |
| A common-kernel route difference is erased by the first later data action | `PositiveResetNoGo.commonKernel_route_erased` |
| Transverse rank-two quotient fibres meet in the bilinear ray `[rv:us:vs]` | `PositiveResetNoGo.sameRay_bilinearFibrePoint` |
| A homogeneous radix prepend cylinder has determinant `B²(B−1)(d_b−d_c)` | `PositiveResetNoGo.radixCylinder_det`, `PositiveResetNoGo.radixCylinder_det_ne_zero` |
| Three positive letters evaluate surjectively onto the binary free group | `PositiveFreeCancellation.triangleEvaluate_surjective` |
| A faithful free-group action cannot eliminate the third triangle control by a positive word in the first two | `PositiveFreeCancellation.triangleGenerator_z_not_positive_of_injective` |
| Three positive letters cover every prescribed first-exponent slice exactly | `PositiveFreeCancellation.firstExponent_triangleEvaluate`, `PositiveFreeCancellation.triangleSliceEvaluate_surjective` |
| Positive identity-triangle padding preserves both value and affine weight | `PositiveFreeCancellation.triangle_identity_padding` |
| Quotient-blind boundaries accepting an element and its square admit a nonempty identity witness | `PositiveFreeCancellation.exists_nonempty_identity_witness` |
| A positive cyclic morphism evaluates as one power with its additive word weight | `CyclicBinaryBoundary.positiveEvaluate_cyclic` |
| Cyclic-side fixed-boundary equality is exactly weighted-trace/cyclic-corridor intersection | `CyclicBinaryBoundary.exists_boundaryEquation_iff_trace_inter_corridor_nonempty` |
| An ambient endomorphism extension turns fixed-boundary equality into endomorphism-twisted conjugacy | `ExtendableBinaryBoundary.boundaryEquation_iff_endoTwistedConjugator` |
| All endomorphism-twisted conjugators form one twisted-stabilizer right coset | `ExtendableBinaryBoundary.endoTwistedConjugator_iff_stabilizer_mul` |
| Extendable fixed-boundary existence is exactly positive-trace/twisted-class intersection | `ExtendableBinaryBoundary.exists_boundaryEquation_iff_trace_inter_endoTwisted_nonempty` |
| Invertible positive transitions carry each spelling-fibre span exactly along the group orbit | `PositiveFreeCancellation.positiveFibreSpan_word_map_eq`, `PositiveFreeCancellation.positiveFibreSpan_word_symm_map_eq` |
| Every nonzero vanished three-dimensional fibre has rank one or two | `PositiveFreeCancellation.positiveFibreSpan_finrank_one_or_two`, `PositiveFreeCancellation.positiveFibreSpan_eq_ker_of_finrank_two` |
| The identity fibre is the seed orbit of its unital identity-word operator algebra | `PositiveFreeCancellation.positiveIdentityAlgebra_map_apply_eq_fibre` |
| Triangle letters and their linear inverses give the exact group-orbit edges on fibre spans | `PositiveFreeCancellation.triangleFibreSpan_letter_map_eq`, `PositiveFreeCancellation.triangleFibreSpan_letter_symm_map_eq` |
| Every injective transition on a finite invariant semantic fibre pumps a positive period | `PositiveFreeCancellation.finiteFibre_identity_pumps` |
| A singular one-coordinate lift has the quotient kernel and absorbs every quotient identity | `PositiveFreeCancellation.singularLift_kernel_eq_quotientKernel`, `PositiveFreeCancellation.singularLift_absorbs_quotientIdentity` |
| The triangle-irreducible Hankel support has six independent rows over every field | `PositiveFreeCancellation.forbiddenTripleSupport_rows_linearIndependent` |
| Every row-column realization of the triangle-irreducible support needs six states | `PositiveFreeCancellation.six_le_card_of_forbiddenTripleSupport` |
| A one-sided inverse in a finite-dimensional algebra is two-sided | `DirectedCancellation.mul_eq_one_reverse_of_finiteDimensional` |
| Complete value-context absorption of one cancellation forces the reverse | `DirectedCancellation.reverse_value_context_cancellation_of_forward` |
| Projectively separating zero-context absorption forces the reverse | `DirectedCancellation.reverse_zero_context_cancellation_of_forward` |
| Asymmetric zero cancellation excludes every nonzero scalar identity and global projective separation | `DirectedCancellation.asymmetric_zero_context_cancellation_not_smul_one`, `DirectedCancellation.asymmetric_zero_context_cancellation_forces_projective_blindness` |
| Every separator-bracketed word factors through the separator image | `StableConeCompression.stableProduct_eq_rangeCompressed` |
| A rank-one separator erases stable-block order into scalar multiplication | `StableConeCompression.exists_stableProduct_eq_smul_of_finrank_range_eq_one` |
| Positive rank-two generators make every contextual deletion strictly monotone | `DirectedCancellationCountermodel.push_rank`, `DirectedCancellationCountermodel.pop_rank`, `DirectedCancellationCountermodel.context_deletion_score_strict` |
| The explicit monotone blocks remain noncommuting and follow every A4 cover | `DirectedCancellationCountermodel.blocks_do_not_commute`, `DirectedCancellationCountermodel.code_scores_strict_on_covers` |
| Every exact diagonal paired-series bridge needs six states | `paired_exact_diagonal_twoChannel_state_lower_bound` |
| Every literal Neary CHHN placement needs six exact states | `chhnNeary_exactRepresentation_six_le_card` |
| Every two-state pushout word obeys its suffix decoder | `twoStateProduct_mulVec_phaseVector`, `twoStateCoefficient_eq_controlled` |
| A two-state reset has rank three; separated destinations have rank four | `twoStateDataMatrix_rank_eq_three_of_eq`, `twoStateDataMatrix_rank_eq_four_of_ne` |
| The integer two-state family is mortal exactly at a nonempty controlled scalar zero | `twoStateMortalityFamily_int_mortal_iff_nonempty_zero` |
| Promised positive overlap-queue acceptance is exactly mortality of three integer `4 × 4` matrices | `OverlapQueue.mortality_iff_accepts` |
| Every long accepted overlap queue has a state-preserving pure-deletion role | `OverlapQueue.pure_deletion_of_accepts_large` |
| Promised zero-framed binary context-2 Lag reachability is exactly mortality of three integer `4 × 4` matrices | `OverlapLag.mortality_iff_accepts` |
| Zero-framed binary context-2 Lag acceptance is exactly `(n=1 ∧ U=ε) ∨ (V=ε ∧ U∈0*)` | `OverlapLag.accepts_iff`, `OverlapLag.mortality_iff_syntax` |
| A fixed morphism cannot identify a terminal with its own compulsory return frame | `OverlapLag.terminal_image_ne_frame` |
| Every regular safe word preserves the oriented `3`-adic exterior flag | `ParabolicBlade.exteriorState_safe_word_flag`, `ParabolicBlade.exteriorState_safe_word_wall_orientation` |
| Every concrete defect skeleton without a bad four-periodic run is nonzero | `ParabolicBlade.defectSkeletonProduct_ne_zero_of_not_bad` |
| Neither shortest opposite-phase bad run closes when all three atoms are `b` | `ParabolicBlade.bridge_bZero_bTwo_bOne_det_ne_zero`, `ParabolicBlade.bridge_bOne_bTwo_bZero_det_ne_zero` |
| The shortest `0|2|1` bad run does not close with a `c` defect and `b` endpoints | `ParabolicBlade.bridge_bZero_cTwo_bOne_det_ne_zero` |
| Every nonempty pure-defect block has an invertible bridge | `ParabolicBlade.pureDefect_bridge_det_ne_zero` |
| A varying wall chain vanishes exactly at one consecutive projective incidence | `ParabolicBlade.bridgeFractureChain_eq_zero_iff` |
| A regular wall bridge has the explicit nonzero annihilating cokernel `(v,-4w)` | `ParabolicBlade.bridgeCokernel_eq_exteriorTail`, `ParabolicBlade.bridgeCokernel_regular_word_ne_zero`, `ParabolicBlade.bridgeCokernel_vecMul_bridge_of_wall` |
| A regular wall bridge has a canonical nonzero right kernel | `ParabolicBlade.bridgeKernel_regular_word_ne_zero`, `ParabolicBlade.bridge_mulVec_bridgeKernel_of_wall` |
| Incidence with a safe right wall forces a strict phase-selected transport chamber | `ParabolicBlade.safeWall_incidence_orients_transport`, `ParabolicBlade.safeWall_rejects_balanced_transport` |
| Every nonempty complete semantic block has a negative original bridge determinant | `ParabolicBlade.bridge_semanticWordMiddle_det_neg` |
| Every nonempty complete original Neary word has a negative bridge determinant | `ParabolicBlade.completeTileProduct_eq_semanticWordMiddle`, `ParabolicBlade.bridge_completeTileProduct_det_neg` |
| A fixed original incidence vanishing on the formal terminal plane vanishes on the whole length plane | `ParabolicBlade.semanticIncidence_terminal_forces_length`, `ParabolicBlade.no_fixed_semanticIncidence_terminal_zero_set` |
| The actual Neary formal terminal plane cannot be recognized by fixed original endpoint rays | `ParabolicBlade.no_fixed_semanticIncidence_neary_terminal_zero_set` |
| The two mixed-gap endpoint equations conditionally compile exact Neary terminal matching | `ParabolicBlade.conditional_semanticBridgeProduct_zero_iff_terminal` |
| Complete semantic contexts miss both conditional-compiler endpoint rays | `ParabolicBlade.no_complete_semantic_left_target`, `ParabolicBlade.no_complete_semantic_right_target` |
| The retuned family has one singular reduced atom, at gap two after `b` | `ParabolicRetuned.atom_det_eq_zero_iff` |
| The retuned bridge determinant is exactly the Neary terminal language | `ParabolicRetuned.bridge_tileProduct_det_eq_zero_iff_terminal_match` |
| One fixed minor of a literal retuned three-generator context recognizes `pairedCoefficient = 0` | `ParabolicRetuned.contextWord_product`, `ParabolicRetuned.physicalMinor_decoded_det_eq_zero_iff_pairedCoefficient` |
| A matched retuned context is nonzero and right annihilation is exactly annihilation of its fixed terminal row | `ParabolicRetuned.physicalContext_ne_zero`, `ParabolicRetuned.physicalContext_mul_eq_zero_iff_terminalRow` |
| Complete-gap continuations cannot annihilate the retuned terminal row | `ParabolicRetuned.terminalRow_vecMul_physicalMiddle_ne_zero` |
| The admissible source `(3,bbcc)` has no genuine terminal word, yet one malformed context is killed exactly by the lawful terminal-row annihilators | `ParabolicRetuned.poison_no_terminal_match`, `ParabolicRetuned.poisonContext_append_zero_iff`, `ParabolicRetuned.poison_fixedTerminalRow_obstruction` |
| Every instantiation of the original conditional endpoint compiler kills a regular gap-thirty pseudo-terminal on the admissible nonhalting source `(3,bbcc)` | `ParabolicRetuned.poison_originalEndpointCompiler_obstruction` |
| Exact left-context toggle fusion is immortal | `exactLeftToggleFusion_immortal` |
| A finite closed-token queue halts iff no reachable token lies on a dependency cycle | `closedSubstitutionHalts_iff_noReachableCycle` |
| Two private quotient states cannot isolate the Neary rule phase | `twoPrivateState_ruleScale_eq`, `neary_twoPrivateState_phaseCompiler_impossible` |
| A noninjective binary morphism cannot realize both Neary macro upper words | `binarySpell_not_injective_commute`, `neary_exact_internal_final_code_impossible` |
| Every binary word has the exact six-state coefficient | `pairedBinaryRow_wordProduct`, `pairedBinaryCoefficient_eq_sideCoefficient` |
| Every four-role word has a two-bit encoding | `decodePairedBinary_surjective` |
| Canonical paired-binary mortality products span `M₆(ℚ)` | `pairedBinaryMortality_wordProductSpan_eq_top` |
| Canonical structured `Z₆(2)` instance iff tag halting | `nearyScalarZero62_hasZero_iff_tagHaltsFrom` |
| Free-monoid `Z₆(2)` instance iff tag halting | `nearyScalarZero62_hasZeroStar_iff_tagHaltsFrom` |
| Both `Z₆(2)` generators fix `e₁` | `nearyScalarZero62_fixes_anchor` |
| Every scheduled binary word has the decoded source coefficient | `scheduledRow_wordProduct`, `scheduledCoefficient_eq_sideCoefficient` |
| Every tile history has a scheduled binary encoding | `decodeScheduled_historyCode` |
| A scheduled zero has no incomplete clock cycle | `decodeScheduled_is_tileHistory_of_coefficient_zero`, `scheduledCoefficient_zero_length_dvd` |
| Scheduled scalar zero iff the terminal equation and tag halting | `scheduledBinary_zero_iff_terminal_match`, `scheduledBinary_zero_iff_tagHaltsFrom` |
| Width-three scheduled series has a nonsingular `5 × 5` Hankel minor | `scheduledWidthThreeHankel_det_ne_zero` |
| Every exact width-three rational realization needs five states | `scheduledWidthThree_exact_state_lower_bound`, `scheduledWidthThree_native_state_card`, `scheduledWidthThree_native_represents` |
| Every coupled width-three body with at most one `c` halts | `coupled_halts_of_count_c_le_one` |
| Every exact code-halting source family emits a body with at least two `c` letters | `exact_source_has_body_with_two_c` |
| Every nontrivial even adjacent-two-`c` coupled queue halts or enters the lower cycle | `adjacentBody_coupled_normal_form` |
| Halting of every such coupled queue is constructively decidable | `adjacentBodyCoupledHaltsDecidable` |
| Every nontrivial even body `b^p c c b^s` has two explicit nonhalting queues | `lowerCycleQueue_not_halts`, `upperCycleQueue_not_halts` |
| The separated body `bb c bⁿ c bⁿ` has an exact `Cₙ→Dₙ→Cₙ` cycle when `n≡0,1 (mod 3)` | `SeparatedTwoCOrbit.cycleQueue_step`, `SeparatedTwoCOrbit.zeroResidue_cycle`, `SeparatedTwoCOrbit.oneResidue_cycle` |
| Every positive non-residue-two diagonal separated body has a nonhalting coupled input | `SeparatedTwoCOrbit.separated_not_tagHaltsFrom` |
| Every diagonal separated body with `n≡8 (mod 9)` has a halting coupled input | `SeparatedTwoCResidue.eightResidue_tagHaltsFrom` |
| Every diagonal separated body with `n≡5 (mod 9)` has a halting coupled input | `SeparatedTwoCResidue.fiveResidue_tagHaltsFrom` |
| Every diagonal separated body with `n≡2,20 (mod 27)` has a halting coupled input | `SeparatedTwoCResidue.twoModuloTwentySeven_tagHaltsFrom`, `SeparatedTwoCResidue.twentyModuloTwentySeven_tagHaltsFrom` |
| A canonical four-active-`c` block has an exact two-copy expansion | `SeparatedTwoCResidue.fourCQueue_reaches_final` |
| Every diagonal separated body with `n≡11 (mod 81)` has a halting coupled input | `SeparatedTwoCResidue.elevenModuloEightyOne_tagHaltsFrom` |
| A canonical block reproduces across any suffix beginning with at least two unary letters | `SeparatedTwoCResidue.fourCBlock_bRun_reaches_final` |
| The centered one/two-block macro is accessible from its initial defect | `SeparatedTwoCDiagonal.fourCCentered_initial_accessible` |
| Every diagonal separated body with `n≡11 (mod 27)` has a halting coupled input | `SeparatedTwoCDiagonal.elevenModuloTwentySeven_tagHaltsFrom` |
| Every diagonal separated body with `n≡2 (mod 3)` has a halting coupled input | `SeparatedTwoCDiagonal.twoModuloThree_tagHaltsFrom` |
| A coupled diagonal separated source halts exactly when `n≡2 (mod 3)` | `SeparatedTwoCDiagonal.diagonal_tagHaltsFrom_iff` |
| Every positive even two-`c` body off middle phase two has a canonical one-active-`c` cycle | `SeparatedTwoCShear.canonicalCycle_reachesIn`, `SeparatedTwoCShear.canonicalCycle_not_tagHaltsFrom` |
| Every sheared body `b^(3t+2) c b^(n+t) c b^n` satisfies the width-three source envelope | `SeparatedTwoCShear.shearedBody_admissible` |
| Every coupled sheared source with `n+t≢2 (mod 3)` is nonhalting | `SeparatedTwoCShear.shearedInitial_reaches_cycle`, `SeparatedTwoCShear.sheared_not_tagHaltsFrom` |
| Every coupled sheared source with `n+t=9k+8` and `t≢2 (mod 3)` halts | `SeparatedTwoCShear.shearedEight_tagHaltsFrom` |
| Every coupled sheared source with `n+t=27k+26` and `t≡2,5 (mod 9)` halts | `SeparatedTwoCShear.shearedTwentySix_tagHaltsFrom` |
| The matched six-`c` macro drains two joint phases in middle residues two and five modulo nine | `SeparatedTwoCShear.shearedMatched_tagHaltsFrom` |
| The complementary phase-mismatch macro drains when its joint quotient is two modulo three | `SeparatedTwoCShear.shearedComplementary_tagHaltsFrom` |
| The shear-residue-two mismatch macro drains when its shear quotient matches the middle quotient phase | `SeparatedTwoCShear.shearedShearResidueTwo_tagHaltsFrom` |
| A centered sheared pair defect in the omitted image interval is accessible | `SeparatedTwoCShear.shearedCentered_double_accessible`, `SeparatedTwoCShear.shearedCentered_triple_accessible` |
| Both phase-mismatched residual families are exact centered pair queues with defects in that image gap | `SeparatedTwoCShear.shearedComplementaryResidual_eq_centered`, `SeparatedTwoCShear.shearedShearResidueTwoResidual_eq_centered`, `SeparatedTwoCShear.shearedComplementaryDefect_imageGap`, `SeparatedTwoCShear.shearedShearResidueTwoDefect_imageGap` |
| Every coupled sheared source over middle residues two and five modulo nine whose shear phase differs from its middle quotient phase halts | `SeparatedTwoCShear.shearedPhaseMismatch_tagHaltsFrom` |
| Every binary prefix-machine word has one decoded block per row | `prefixMachine_run`, `WeightedTransducer.wordProduct_apply` |
| Prefix-machine mortality iff five-matrix mortality | `prefixMachine_mortal_iff_normalized` |
| Both prefix generators share the ten-dimensional image | `prefixProjection_generator` |
| Ten-dimensional mortality iff prefix-machine mortality | `restrictedPrefixGenerator_mortal_iff_prefixMachine` |
| Canonical `M₁₀(2)` instance mortal iff tag halting | `nearyMortality102_mortal_iff_tagHaltsFrom` |
| Every zero-padded `M₁₀₊ₙ(2)` instance iff tag halting | `nearyMortality10Plus_mortal_iff_tagHaltsFrom` |
| A singular two-generator pair is mortal iff its complete return family is mortal | `ReturnFamily.pairGenerator_isMortal_iff_returnFamily` |
| Arbitrary transitions with factored cuts of any rank are mortal iff the transitions are mortal or one nonempty bridge path vanishes | `InterfaceCompression.isMortal_iff` |
| With rank-one cuts, that path condition is one row seeing zero through one transition word at one column | `InterfaceCompression.isMortal_rankOne_iff` |
| The width-three `bb` nine-dimensional compiler has the benchmark tilted geometric moments | `TiltedGeometricHankel.benchmark_return_eq_moment` |
| Every exact benchmark tilted geometric-tail realization in the zero-language chamber needs dimension at least nine | `TiltedGeometricHankel.nine_le_card_of_tilted_geometric_transfer_moments` |
| The nine-dimensional transition has no zero pure power | `ChangedSeparatorRealization.transition_pow_ne_zero` |
| Every return of the nine-dimensional realization is a nonzero scaling of one tilted role | `ChangedSeparatorRealization.returnMatrix_eq_scaled_tiltedFamily` |
| The rational nine-dimensional pair is mortal iff the paired scalar series vanishes | `ChangedSeparatorRealization.generator_mortal_iff_paired_zero` |
| Every entry of the effective integer nine-dimensional pair is primitive recursive | `ChangedSeparatorRealization.effectiveIntegralGenerator_entry_primrec` |
| The primitive-recursive integer nine-dimensional pair is mortal iff tag halting | `ChangedSeparatorRealization.effectiveIntegralGenerator_mortal_iff_tagHaltsFrom` |
| The canonical `M₉(2)` construction is primitive recursive | `nearyMortality92_primrec` |
| Canonical `M₉(2)` instance mortal iff tag halting | `nearyMortality92_mortal_iff_tagHaltsFrom` |
| Every zero-padded `M₉₊ₙ(2)` construction is primitive recursive | `nearyMortality9Plus_primrec` |
| Every zero-padded `M₉₊ₙ(2)` instance is mortal iff tag halting | `nearyMortality9Plus_mortal_iff_tagHaltsFrom` |
| Appending two paired toggles preserves every coefficient, and absorbing one preserves nonempty zero reachability | `pairedCoefficient_append_toggle_toggle`, `pairedTrailingToggle_hasNonemptyZero_iff` |
| A rank-four short leaf and rank-three depth-three leaf tax an exact prefix comb by ten states | `VariablePrefixRankTax.ten_le_of_rank_four_short_rank_three_deep` |
| Opposite rank-four and rank-three branches tax a balanced exact prefix layout by eleven states | `VariablePrefixRankTax.eleven_le_balanced_rank_four_rank_three` |
| Mathlib code halting has a verified `TM2` interpreter | `exists_universalTM2` |
| Fixed two-tag halt-label reachability iff code halting | `UniversalTwoTag.reaches_halt_iff` |
| Emitted restricted-tag halting iff code halting | `UniversalNeary.tagHaltsFrom_iff_codeHalts` |
| Every Cook–Neary source body contains the distinguished letter `b` | `RestrictedTagSource.b_mem` |
| Code halting many-one reduces to binary `GPCP(4)` | `UniversalNeary.codeHalts_reduces_gpcp4` |
| Binary `GPCP(4)` solvability is not computable | `UniversalNeary.gpcp4_not_computable` |
| Code halting many-one reduces to `M₃(5)` | `UniversalNeary.codeHalts_reduces_mortality35` |
| `M₃(5)` mortality is not computable | `UniversalNeary.mortality35_not_computable` |
| Code halting many-one reduces to `M₄(4)` | `UniversalNeary.codeHalts_reduces_mortality44` |
| `M₄(4)` mortality is not computable | `UniversalNeary.mortality44_not_computable` |
| Code halting many-one reduces to `Z₆(2)` | `UniversalNeary.codeHalts_reduces_scalarZero62` |
| `Z₆(2)` scalar zero is not computable | `UniversalNeary.scalarZero62_not_computable` |
| Code halting many-one reduces to `M₁₀(2)` | `UniversalNeary.codeHalts_reduces_mortality102` |
| `M₁₀(2)` mortality is not computable | `UniversalNeary.mortality102_not_computable` |
| Code halting many-one reduces to `M₉(2)` | `UniversalNeary.codeHalts_reduces_mortality92` |
| `M₉(2)` mortality is not computable | `UniversalNeary.mortality92_not_computable` |
| Code halting many-one reduces to every `M₉₊ₙ(2)` | `UniversalNeary.codeHalts_reduces_mortality9Plus` |
| Every `M₉₊ₙ(2)` mortality predicate is not computable | `UniversalNeary.mortality9Plus_not_computable` |
| Two-tag executions reach their cyclic firing phase | `CyclicTag.reaches_firing_phase` |
| A woven compiler word emits its prescribed track | `read_wholeAppendant_track` |
| One arbitrary ordinary cyclic pulse has a nonempty physical simulation | `read_next_dataBit_transGen` |
| Literal Neary initialization reaches the token invariant | `read_initialQueue` |
| Every nonfiring cyclic execution is simulated | `read_avoidingReaches` |
| A run reaching the distinguished pulse reaches its first such pulse | `read_until_firing` |
| The distinguished pulse appends the halting seed | `read_to_haltingSeed` |
| Exact-empty firing leaves only junk before the seed | `read_exact_firing_to_haltingSeed` |
| Exact-empty cyclic firing forces restricted-tag halting | `read_exact_firing_halts` |
| A two-atom garbage reserve cannot halt | `GarbageBoundary.not_tagHaltsFrom` |
| Restricted-tag halting reflects a reachable distinguished cyclic firing | `compiled_halts_implies_firing` |

## Logical Foundation

Lean checks proof terms in dependent type theory with inductive and quotient types and an
impredicative, proof-irrelevant `Prop`. Mathlib supplies proved definitions and lemmas; it is not
a second proof engine. Tactics such as `simp` and `omega` produce terms that Lean's kernel checks.

For every publication-facing theorem, `#print axioms` reports only:

```text
propext
Classical.choice
Quot.sound
```

These provide propositional extensionality, ordinary classical choice, and quotient soundness.
The project declares no axiom and uses no `sorry`, `admit`, `unsafe`, `partial`, `native_decide`,
external declaration, or unverified proof certificate.

The operational trusted computing base comprises the Lean kernel implementation, executable,
runtime, operating system, hardware, and the correctness of the formal specification. Parsers,
elaborators, tactics, and mathlib lie outside the logical trusted core because the kernel checks
their resulting terms.

## External Boundary

There is no unformalized theorem boundary in the binary `GPCP(4)`, `M₃(5)`, `M₄(4)`, `Z₆(2)`,
or `M₁₀(2)` undecidability proofs. Neary's Table 2 and Cocke–Minsky's tag construction are
historical sources for locally defined compilers, not imported premises. Mathlib's
kernel-checked noncomputability theorem for `Nat.Partrec.Code` supplies the source predicate.

CHHN's generator–dimension and scalar-to-corner frontier transports remain external paper
theorems. Bibliographic priority claims likewise depend on the recorded literature audits rather
than Lean.

The arbitrary-rational part of `G3-O02` remains an audited function-field theorem, not a formal
dependency. Lean checks its exact finite algebra, invariant-pencil rigidity core, and terminal
consumer, but not yet the dense-orbit extension or arbitrary rational-function rigidity.

The stationary closed-block part of `G3-O08` remains an audited finite-dimensional theorem, not
a formal dependency. Lean checks its erasing exact-macro special case and its integral residual
case splits, but not yet the abstract one-dimensional-kernel assembly or the universal-body
membership corollary.

The rational serializer theorem `G3-O13` and bounded-residual decision theorem `G3-D01` remain
audited paper theorems. Lean checks their canonical block-semantic interface and the final
fractional-contribution throat, but not the generic asynchronous-transducer pumping construction,
three-pulse factor classification, or extracted finite residual decision graph.

The virtually cyclic decision theorem `G3-D02` remains audited. Lean checks the discrepancy
transition calculus on which it acts, but not the two-power eventual-periodicity algorithm or the
one-counter reachability reduction.

The priority-affine atlas theorem `G3-D04` remains audited above its transition seam. Lean proves
the exact guarded-translation macro, while the finite atlas assembly and VASSnz reachability
algorithm are external. The latter is supported by the fully inspected metadata-only synopsis of
Guttenberg, Czerwiński, and Lasota's LICS 2025 theorem.

The priority-triangular extension `G3-D05` has the same external boundary. Lean proves the exact
drain-stage gadget and the strict containment of resets beyond finite translations. The finite
cascade through private modes and the imported VASSnz decision theorem remain audited. No Lean
declaration claims decidability for feedback, cyclic transfer, nonlinear multiplication,
incomparable tests, or changing priority.

The functional phase-transfer theorem `G3-D06` is kernel-checked through construction of the
positive symbol weight. The last step, enumeration of the finite bounded word graph for fixed
endpoints, is audited. No Lean declaration claims that a fork retaining mixed word memory, an
empty-consume pump, or a nonfunctional splitting quotient is decidable or universal.

The pure-phase fork theorem `G3-D07` is kernel-checked at its additive diagonal and canonical-fork
arithmetic core. The regular trace-language construction, effective Parikh projection, residue
grammar, and reduction to one-dimensional GVAS reachability are audited. Bizière and Czerwiński's
Theorem 1 supplies the external decision procedure. The claim is confined to nonempty phase-pure
consumes and outputs with one return word; mixed persistent words, empty consumes, and split
recurrent transport remain outside.

For `G3-O03`, Lean checks the null-history counterexample, minimum-body uniqueness, base-five
encoder, exact same-zero theorem, and integral mortality lift. The statement that both phase graph
closures are full products, with one-dimensional generic fibers, remains an independently audited
Zariski-density calculation rather than a formal dependency.

For `G3-O06`, Lean additionally checks that both periodic data controls have exact common kernel
`ℚ(1,1,0)`, that the toggle sends its generator to `(1,-1,0)`, and that either next data control
recovers `(2,0,0)`. This is the formal non-invariant kernel shuttle promised by the all-word
periodic recurrence; it does not make the fixed boundary constants source-uniform.

For `G3-O18`, Lean proves injectivity of the variable-radix role code, the exact state recurrence
under fixed integral transverse-kernel controls on every raw word, the scalar equality with one
prescribed code, both coordinate kernels, and the complete minimum-body paired equivalence. The
projective blow-up description is not a formal dependency: every actual orbit stays in the
affine chart with homogeneous coordinate one.

For `G3-O26`, Lean quantifies over an arbitrary rational row on that fixed orbit. Surjectivity of
the paired decoder and a leading toggle expose both phase evaluations for each terminal history.
The two distinct `bcbc` terminal forks force the row to zero; the explicit checked near-fork then
contradicts same-zero exactness. The uniform theorem quantifies over every set-theoretic
source-dependent row family and requires exactness only on admissible bodies, so no separate
computability premise is needed. It fixes the `G3-O18` controls and column and makes no claim
against different two-dimensional transverse dynamics.

For `G3-O27`, Lean no longer fixes the controls, row, or column. It assumes both rational
three-dimensional data matrices are singular and the toggle satisfies the matrix identity
`T²=sI` for one nonzero scalar `s`; the exact-involution theorem is the specialization `s=1`.
Every raw control word then lands in one of six fixed linear subspaces: the two boundary spans and
the two data images, each before and after one toggle. The boundary spans have vector dimension at
most one; the data carriers have dimension at most two and become projective lines only at exact
rank two. Lean proves that any row cuts each carrier in the whole carrier or a subspace of vector
dimension at most one, and transfers a same-zero hypothesis into an exact canonical-section
description on the complete free control monoid. The canonical label uses only leading-toggle
parity and the first data control, so whole-chart acceptance is finite-mode; every non-whole
section is projectively at most one point. This does not decide point reachability under arbitrary
rational projective-line transitions. Its connection to `G3-O04` requires that the six charts
additionally admit the shared finite-mode integral affine normalization and expanding-or-
stationary law used there. The remaining finite rational `P¹` atlas may share the `M₂(3)` core.

For `G3-O29`, Lean proves the exact shared core. A two-state matrix `A` is lifted as `UAV`, where
`U : ℚ²→ℚ³` includes the first coordinate plane, `V : ℚ³→ℚ²` projects onto it, and `VU=I₂`.
Every lift is singular; if `A` is invertible, its lift has rank exactly two and image exactly
`im U`. Both data generators therefore share one invariant plane, and the toggle is `I₃`. The
recursive `eraseToggles` function deletes every raw toggle while preserving data-letter order.
Lean proves equality of the three-state and two-state columns and scalar coefficients for every
raw word, then proves the existential converse using the toggle-free data-word section. Thus the
one-chart subfamily is instancewise equivalent to arbitrary two-generator rational scalar
incidence. Combined with the separately audited `D2-S01` reduction, this makes the full atlas at
least `M₂(3)`-hard; the Lean theorem itself does not formalize that separate mortality
equivalence or reduce arbitrary multi-chart atlases to one chart.

For `G3-O30`, Lean fixes the rational diagonal toggle `T=diag(1,2,3)` and a rank-two data family
`D_s` whose image has normal `(1,1,s)`. It proves `Tⁿ=diag(1,2ⁿ,3ⁿ)`, `det T=6`, and
`T²≠qI` for every rational scalar `q`. Every `D_s` and `TⁿD_s` has rank exactly two. The literal
raw word with `n` leading toggles followed by one data control has product `TⁿD_s`. Its image is
annihilated by `(6ⁿ,3ⁿ,s·2ⁿ)` and contains `(1,−2ⁿ,0)`. For `n<m`, the later normal evaluates
that earlier vector as `3^m(2^m−2^n)`, which is nonzero. Lean therefore proves injectivity of
`n↦im(TⁿD_s)` uniformly in `s`. This is an infinite-carrier counterexample to extending G3-O27
beyond projective involution, not a terminal-row construction or paired same-zero theorem.

For `G3-O31`, Lean takes an arbitrary row and the actual carrier submodules from `G3-O30`. Whole-
plane vanishing at depths `n<m` evaluates the first spanning vectors as
`a=b2ⁿ=b2ᵐ`; strict growth forces `a=b=0`. Evaluation of the second spanning vector then gives
`c3ⁿ=0`, hence `c=0`. The formal theorem is uniform in the source parameter and derives the row
equality extensionally. Its public corollary states that the set of whole-carrier depths of every
nonzero row is a subsingleton. Proper line intersections at all remaining depths are expressly
outside the result.

For `G3-O32`, Lean evaluates an arbitrary fixed row-column pair on those carriers as
`A−B2ⁿ−C3ⁿ`. Three ordered zero depths yield two difference equations whose determinant is a
generalized-Vandermonde minor. Lean proves that minor positive for all positive gaps by an exact
induction, so three zeros force `A=B=C=0`. The zero set therefore has extended-natural cardinality
at most two unless it is all of `ℕ`. Both conclusions are exact: one row-column pair has zeros at
depths zero and one, while the family `(2ᴺ,1,0)` on the first input column vanishes exactly at an
arbitrary prescribed depth `N`. The theorem fixes the row, column, and source while varying depth;
it does not exclude source-computed delayed targets or moving line sections as a whole.

For `G3-O33`, Lean fixes the total source-dependent column `(s²+1,1,0)` and proves positivity of
both `s²+1` and `s²+s+1` over `ℚ`. Dividing an arbitrary coefficient triple `(A,B,C)` by those
two factors gives a pole-free row whose terminal coefficients are exactly `(A,B,C)`. The resulting
fixed-column map from rows to coefficient triples is formally surjective for every source. A
function-parametric corollary realizes the zero set `{N(σ)}` for arbitrary source parameter and
target-depth functions. This closes algebraic coefficient fitting as a possible obstruction, but
says nothing about mapping the complete raw control monoid or paired terminal histories to the
selected depth.

For `G3-O34`, Lean compares the certified `bcbc` terminal prefix and nonterminal near-fork from
`BranchingHistory`. Their toggle positions coincide, and the literal `G3-O30` generator maps both
data letters to the same matrix, so their full word products are definitionally reducible to the
same matrix expression. The formal contradiction quantifies over arbitrary rows and columns:
same-zero recognition transfers terminal zero across product equality and contradicts the proved
nonterminal coefficient. This kills only the letter-blind generator. Distinct data maps retaining
the infinite carrier and terminal section remain open.

For `G3-C06`, Lean left-multiplies the second data map by one fixed matrix of determinant `−4`.
Both source-dependent data maps remain exact rank two and are uniformly distinct. Since the first
map and diagonal toggle do not change, literal `tⁿb` words still produce the `G3-O30` carrier
matrices, and the `G3-O33` coefficient section still realizes every delayed singleton on them.
Direct multiplication of the `bcbc` terminal and near-fork controls gives separating entry
`6(2s²−5s+4)`; Lean proves the quadratic positive for every rational source. This is a candidate
mechanism, not a same-zero compiler. `G3-O35` closes it rather than supplying the missing
converse.

For `G3-O35`, Lean factors the complete flat and nested four-stroke fork blocks through their
first two coordinates. Both quotient determinants are `1296s⁸`; their commutator determinant is
`−144s⁶c(s)²p(s)`. The rational-root theorem plus exhaustive kernel checks modulo `7` and `13`
prove that `c` and `p` have no rational roots. At every `s≠0`, the three certified terminal forks
`[false]`, `[false,false]`, and `[false,true]` therefore force the terminal boundary row to zero.
Invertibility of the flat quotient then kills the fixed prefix row, producing a certified false
zero; a degenerate terminal column instead makes the one-letter data control a false zero. At
`s=0`, Lean proves that terminal `ctbcbtcbt` and nonterminal `ctbcbcbbb` have identical target
products. The final theorem quantifies over all rational parameters and all row-column pairs and
rejects `bcbc` same-zero recognition for the exact `G3-C06` generator.

`G3-S03` removes the coordinates from that postmortem. For arbitrary rational three-state
controls, the span of the toggled boundary column under all flat/nested `bcbc` null-block words
is invariant under both block products. Exact same-zero recognition makes the transported prefix
row nonzero, the toggled column nonzero, and the entire span a subspace of the row kernel. Lean
therefore proves that this fork carrier is nonzero, proper, and has dimension one or two. A
generic irreducible three-state fork cannot recognize `bcbc`; an invertible fork architecture
must carry its terminal dynamics in a `GL₁` or `GL₂` restriction.

`G3-C07` proves that this restriction does not force both data controls to remain singular. Start
from the exact integral `bcbcbb` recognizer and replace the refreshed data-`b` guard by
`g↦mg+2k+1`. For every even integer `m`, a `b`-headed guard is odd, while data `c` retains the
original accepting-carry equation. Lean proves equality of the complete scalar zero languages on
every raw control word. If `m≠0`, the data-`b` determinant is `5m` and its rational rank is three;
data `c` remains the singular reset. Thus common-kernel and both-data-singular hypotheses are not
available for a general lower bound. The result remains fixed-body and expanding-affine, so it
does not supply the source-uniform compiler required for `M₃(4)`.

`G3-C08` removes the fixed carry from the compiler interface. Lean takes arbitrary integral
`2×2` core matrices for all three raw controls, a core column `q`, and a scalar gate row `g`, and
adjoins one guard coordinate. It proves the exact block-state recurrence on every raw word. If
the second core coordinate is always odd, the persistent data-`b` recurrence
`G(bw)=2G(w)+2h_w(0)+h_w(1)` never vanishes; data `c` refreshes the guard to `gA_wq`, and the
toggle preserves it. The lifted coefficient therefore vanishes exactly on the defined gate
language. Lean also derives the orbit-wide parity invariant from a finite mod-`2` certificate:
an odd initial second coordinate, even lower-left entries, and odd lower-right entries for the
three core generators. It proves both directions of the remaining interface: for one source, and
parametrically for a source-indexed family, same-zero correctness is equivalent to equality
between this gate language and the paired zero language. It also proves `det Â_b=2 det A_b`, full
rational rank when the core block is nonsingular, and `det Â_c=0`. For positive deletion width,
the native terminal converse proves that data-`b`-headed words never vanish; empty-word
rejection and leading-toggle invariance are already formalized. Lean therefore strengthens the
interface to one equation on `c`-headed words: `gA_wq=0` if and only if the paired coefficient of
`cw` is zero.
No theorem asserts that the required source-indexed core exists or that an arbitrary family
parameter is computable. The generic gate equation is the positive two-state
projective-incidence node; an affine specialization remains subject to `G3-O04`.

`G3-S06` specializes that interface to the mixed-prime affine benchmark without hiding the
remaining arithmetic. For any block code from paired controls to raw `D,T` words, Lean proves
that the homogeneous integral product transports the source ratio by exactly the concatenated
affine word. An odd source denominator makes the second coordinate odd on the entire orbit, and
the endpoint row `(d,−c)` vanishes exactly at target `c/d`. The complete `G3-C08` same-zero
condition is therefore equivalent to fixed-endpoint reachability for every encoded suffix.
`D2-S08` concerns unrestricted guarded shell schedules, not this regular raw-word image; applying
its shift additionally requires intermediate-unit semantics and code-image closure. Even under
those extra obligations it preserves the exact normalized mantissa, so it does not create a
finite quotient for the gate. For the fixed `bcbc` source, Lean also checks one accepted suffix
against three nonterminal variants and proves that exactness forces the three induced core
matrices to be pairwise distinct. For endpoint cores it strengthens
this to pairwise distinct affine action functions. Consequently no letterwise map from the three
paired controls to the two raw benchmark letters can work; a surviving route needs genuine
macros with three distinct induced affine maps.

`G3-S08` cancels the fixed terminal prefix on the accepted `bcbc` forks `[]`, `[false]`, and
`[true]`. Raw `D,T` words are injective, so the encoded flat and nested fork blocks both fix the
toggled source. Their control Parikh vectors are equal: each block contains eight data-`b`, four
data-`c`, and four toggle controls. Hence their encoded raw words have equal affine slope. Lean's
word-difference formula then proves that the two fork macros induce the same affine action on all
of `ℚ`, and therefore commute. An exact code consequently supplies either a literal equality of
the expanded raw fork words or a pair of distinct words in the mixed-prime kernel. Lean also
excludes the elementary escape in which all three control macros share one affine fixed point: a
nonempty flat fork has a unique fixed point, toggle injectivity then fixes the source, and the
certified rejected collision suffix reaches the forced target. At the `G3-S08` boundary, the
remaining branch was a non-common-fixed macro triple with a literal morphic relation or a genuine
kernel relation; `G3-S10` closes the literal alternative.

`G3-S10` closes the literal alternative. Cancelling the common macro context reduces literal
flat/nested equality to `yzxyx=xzyxy`. Equal-length splitting gives `yzx=xzy` and `yx=xy`.
Since exactness makes the `x` and `y` affine actions distinct, one word is nonempty; its explicit
rational fixed point is also fixed by the other action. Evaluating `yzx=xzy` there shows that
`x` and `y` agree at its image under `z`. Unless `z` fixes the point, two-point affine rigidity
makes the `x` and `y` actions identical. Thus all three macros share one fixed point, contradicting
`G3-S08`. Lean consequently strengthens the fork dichotomy to a mandatory pair of distinct raw
words inducing the same mixed-prime affine map. Both words have length
`4(2|κ(b)|+|κ(c)|+|κ(toggle)|)`. The only remaining mixed-prime branch is a genuine non-common-
fixed kernel decomposition plus the complete endpoint converse.

`G3-S11` cancels the common bijective prefix and suffix at the action level, not merely in the
free monoid. Every exact code therefore supplies the shorter distinct equal-action pair

```text
κ(c)κ(toggle)κ(b)κ(c)κ(b),
κ(b)κ(toggle)κ(c)κ(b)κ(c),
```

of common length `2|κ(b)|+2|κ(c)|+|κ(toggle)|`. Lean proves that all three macro words are
nonempty and that the two data actions have different slopes and fixed points. If their slopes
are `a,b,c` and their fixed points are `p,q,r`, respectively, the fork equality is exactly

```text
A(p-r)=B(q-r),
B-A=(a-b)(1-c),
```

where `A=(1-a)(1-bc(1-a(1-b)))` and
`B=(1-b)(1-ac(1-b(1-a)))` are positive. Consequently the fixed point belonging to the smaller
data slope lies strictly between the other data fixed point and `r`, hence strictly inside the
common invariant interval `[0,5/2]`. An exact rational search,
owned by `tools/audit_mixed_prime_fork.py`, exhausts all positive macro triples of reduced length
at most `36` and finds none satisfying the required pairwise action distinction and absence of a
common fixed point. The length cut is computational; the context cancellation, positivity, and
exterior geometry are kernel-checked.

`G3-S12` refactors the reduced five-factor equality into an exact one-dimensional transport.
For data actions with slopes and fixed points `(a,p)` and `(b,q)`, Lean defines `τ` as their
crossing and `σ` as the crossing of the palindromic actions `XYX` and `YXY`. It proves

```text
Y Z X Y X(t) - X Z Y X Y(t) = (b-a)(Z(σ)-τ),
```

so unequal data slopes make the fork equality equivalent to `Z(σ)=τ`. Three rational
displacement identities give all four strict order chains among `p,q,σ,τ,r` for contraction
slopes in `(0,1)`. The toggle lies beyond `τ`, while `σ` lies strictly between `τ` and the fixed
point of the more contracting data action.

The same module closes an invalid route from that order to a raw-word descent. For every `n`,
prefixing the two distinct Cassaigne words by `Tⁿ` gives equal affine actions whose leading
translation runs are `n` and `n+2`. Lean also bounds the fixed point of every `TⁿD`-headed word
inside its exact slope-conditioned cylinder. Thus action data cannot select a leading-run
representative even after slope and fixed point are known. A global descent must operate in an
oriented quotient of the mixed-prime word monoid; the theorem does not claim that such a quotient
is finite or confluent.

`G3-S13` resolves the first quotient layer. Lean constructs the proper self-overlap critical pair
of Cassaigne's relation and embeds it into the reduced fork with macro lengths `(26,104,52)` and
total length `312`. The two raw fork words are distinct but induce the same affine action. Their
three macro slopes are pairwise distinct, so this is a genuine fork-shaped kernel collision, not
a repeated macro.

The same module proves why the witness is unusable. A generic full-triple lift has

```text
X=KRᵏ,       Y=KR^(k+s),       Z=R^(t-k-1)H,       R=HK,
```

and its residual core is `RˢK=KRˢ` at action level. The strict affine contractions `Rˢ` and `K`
therefore share a fixed point; `R=HK` propagates it to `H`, hence to all three macros. For the
explicit witness Lean computes the point as `6560881480/3955045357` and proves that its macro
actions are `F,F²,F⁴`. The existing common-fixed obstruction then rejects its complete endpoint
converse for every source and target.

An exact assignment solver complements the formal theorem. Audited word combinatorics bounds all
non-full-triple placements of one of the five base rules or `45` first critical branch pairs by
finite cutoffs at most `225`; exhaustive equality propagation finds none. This is a classification
of the one-context, first-critical hull only. Longer multi-step congruence derivations and
unaudited kernel relations remain outside both the computation and the Lean theorem.

`G3-S14` completes the five-rule quotient. Orienting those `45` critical branch pairs produces a
terminating `50`-rule system with no inclusion ambiguities. An independently replayable exact
certificate enumerates and joins all `450` proper overlaps: `45` close in one step and `405` in
two. Thus the completed rules are a finite convergent presentation of the original congruence,
and normal-form equality decides every fixed congruence query. The certificate replays the
length-`312` fork in four versus five reductions. It also proves that both sides of every
positive-depth odd-family relation are distinct irreducible normal forms, separating the full
affine kernel from this quotient. Convergence does not settle whether every parametric quotient
fork is common-fixed; that existential word equation remains open.

`G3-S15` applies a Parikh cut before further endpoint work. Lean proves uniformly that an
odd-family relation of length `m=29+2k` has unique positive proper balanced prefix cut `3` and
unique balanced suffix length `m-3`; the adjacent aligned letters or short blocks disagree. An
inductive interface enumerates the seven unequal-length off-centralizer cells extracted from a
literal fork placement, and Lean refutes every constructor at every depth. The extraction itself
remains audited word combinatorics. Full prefix/suffix exits enter the already rejected
centralizer, and equal data lengths make the fork layouts identical.

The exact cut certificate also enumerates every balanced cut in the `50` completed rules and all
`405` new second-critical branch pairs. It contracts their contextual search to the
internal/internal bound `N≤2m-5`, hence `N≤113` and `N≤171`. The existing first-generation
search and a new `799,088,198`-geometry union-find replay reject both generations completely as
one-context repairs. This does not classify arbitrary multi-window conversions in the convergent
quotient or affine-kernel relations outside it.

`G3-S16` supplies a new external-kernel mechanism. An exhaustive `2³²`-word census has `44`
independent duplicate edges; cancelling maximal literal contexts gives seven length-`31` and
sixteen length-`32` cores. Each core has one side-contextual `DT` or `TD` insertion whose depth
zero and one signatures agree. Lean's generic `2×2` Cayley-Hamilton theorem propagates every
schema to all depths. A finite periodic-window certificate proves that all `23` schemas remain
irreducible under the completed `50` rules for every depth.

For invertible contexts Lean gives the exact group explanation. The depth-zero equality defines
one connector `P=A⁻¹B`, and `AWC=BWD` is equivalent to `WP=PW`. Thus every raw pump schema is a
centralizer reader; Cayley-Hamilton extends its two-seed propagation to arbitrary commutative-ring
matrices without invertibility.

The same formalization proves that the length-two macros `DT,TD` generate a free binary affine
submonoid. Their common multiplier recovers address length. An exact integer offset code is
decoded from the left modulo two and from the right modulo five, recovering every digit. Each of
the `23` contextual schemas nevertheless accepts only the constant address formed from its chosen
pump: exact alternate-pump substitution is nonzero in every case. A general binary address reader,
not storage, is now the missing interface.

`G3-S17` classifies the balanced cuts in the seven length-`31` pump schemas uniformly at every
depth. Families three, five, and seven have only cut `3`; families one, two, and four add the
moving cuts `30+2i`; family six adds those moving cuts and the static cuts `27,28`. Lean proves
that adjacent-letter agreement at a balanced cut isolates cut `27` on the right or cut `28` on
the left, and that two preceding letters never align.

The moving internal/internal cell is now formally empty at every depth. Length balance forces the
last moving cut and one of the three layouts `(1,2,0,0)`, `(2,1,0,0)`, or `(2,2,1,1)` for
`(|X|,|Y|,|P|,|Q|)`; the literal fork equations then demand incompatible slices of the fixed
prefixes `DTTT` and `TTDD`. Families three, five, and seven are already arithmetically empty in
that cell. For family six, Lean bounds the remaining cut-`27` internal residue by pump power
`11`, and an exact union-find certificate rejects all `156` lawful geometries. Lean also rejects
the cut-`28` one-letter right conjugacy and transports a fixed `25`-letter mismatch across the
weak cut-`27` family. These are local semantic gates, not yet one global theorem extracting every
comparable or same-shorter layout, and they do not cover multi-window quotient conversions.

`G3-S18` supplies the general equality test missing from the free address stack. Lean proves that
the scalar `wordAction(expandAddress(w),0)` is injective for addresses of arbitrary length. The
empty address is isolated by zero; every nonempty code is a unit modulo five, so equality after
clearing denominators forces equal lengths before the fixed-length radix decoder recovers every
digit.

At equal address length, Lean proves two exact scalar comparators. The commutator words `UV` and
`VU` agree at state zero exactly when `U=V`. More importantly, for every arbitrary raw toggle
word `Z`, the reduced physical fork words `VZUVU` and `UZVUV` agree at state zero exactly when
`U=V`. The difference factors as `(u-v)(c(r³-r²+r)-1)` with `0<r<1` and `c≤1`, making the second
factor strictly negative. Unequal lengths cannot be inferred by this five-factor test: for
`A=DT`, the triple `U=A,V=A²,Z=A³` makes both branches `A⁹`, on the already forbidden common-fixed
diagonal. The remaining M₃(4) seam is no longer equality testing. It is dynamic synchronized
address production, or direct routing of two globally injective scalar offsets, together with
the complete malformed-word converse.

`G3-S19` records the resulting carrier tax. Existing endpoint rigidity forces the flat and nested
fork images to be distinct raw words with one affine action. If both images lie in the aligned
address submonoid, `G3-S18` identifies their addresses from their common value at zero and hence
identifies the raw words, a contradiction. Since address expansion preserves concatenation, this
rejects every code that assigns all three fixed controls whole `{DT,TD}` addresses, at arbitrary
and possibly zero lengths. Even with an arbitrary unaligned toggle, equal-length aligned data
macros are impossible because exact endpoint semantics forces their slopes to differ. Interior
address factors remain open: the global fork must break two-letter address phase around them, or
their offsets must reach the terminal gate through a separate channel.

`G3-S20` excludes the first phase-breaking repair. If the two forced fork words are
`P·expandAddress(u)·Q` and `P·expandAddress(v)·Q` for common literal contexts `P,Q`, bijectivity
cancels both contexts from their forced action equality. Scalar address injectivity then gives
`u=v`, and the raw fork words become equal, contradicting endpoint exactness. The addresses may
have unequal lengths and either common context may be empty. A surviving wrapper must therefore
be genuinely asymmetric or noncancellable, or the two offsets must be routed through a separate
terminal channel.

`G3-S21` constructs the exact asymmetric carrier. Any genuine kernel pair `L≠R` with one affine
action makes `L·expandAddress(u)` and `R·expandAddress(v)` action-equal exactly when `u=v`; the
same holds with the cloaks as suffixes. Injectivity cancels prefix cloaks, surjectivity cancels
suffix cloaks, and global address injectivity recovers arbitrary depths and digits. The wrapped
raw words are distinct for every address pair: raw equality would force address equality and then
cancel to `L=R`. Lean instantiates both orientations with every member of the explicit odd kernel
family. What remains is to factor the cloaked branches as the physical `yzxyx/xzyxy` images of
three fixed controls and prove the source-indexed arbitrary-word endpoint converse.

`G3-S22` proves that the prefix factorization has a strict universal size gate. Exact endpoint
semantics makes the data words noncommuting: if they commuted, each would preserve the other's
unique rational fixed point, contradicting their forced fixed-point separation. If a common
aligned suffix in `yzxyx=L·expandAddress(u)` and `xzyxy=R·expandAddress(u)` had length at least
`|x|+|y|`, its two equal-length terminal suffixes would force `yx=xy`. Hence
`2|u|<|x|+|y|`; the exact length equation and nonempty toggle sharpen this to
`2|u|<|x|+|y|<|L|`. No fixed prefix cloak can therefore carry unbounded depth. The associated
exact parity certificate exhausts the resulting finite windows for all `23` base pump cloaks in
both branch orientations: `77,280` geometries, maximum address depth `14`, no survivor. This
finite rejection does not cover pumped/source-varying cloaks, the odd family, or suffix cloaks.

`G3-S23` extracts the necessary suffix invariant uniformly. Removing the proper common address
suffix from the two terminal data blocks exposes nonempty cloak suffixes `L′,R′`. Lean proves
that they have one length `q`, equal `D/T` counts, and satisfy
`2(address_depth+q)<cloak_length`. Exact symbolic replay applies this gate to every pump depth:
after a finite preperiod, every feasible suffix lies inside the two-letter pump plus its fixed
tail, where the Parikh discrepancy is an explicit two-periodic function. Eleven of the `23`
families have nonzero discrepancy in both parities and no balanced preperiod. Family `l32-12` has
the sole preperiodic option `q=2k+5` for `0≤k≤10`; exact parity replay rejects all `2,288`
physical geometries, and the periodic discrepancy is `-1` from `k=11` onward. Twelve families are
therefore globally excluded. Eleven genuine balanced-suffix families remain; their negative
search through pump depth `20` is deliberately not promoted.

`G3-S24` closes those eleven without a cutoff. The `G3-S23` factorization identifies the
complementary cloak heads as `yzx` and `xzy` for nonempty `x,y,z`. Internal length-`r` factors
cancel, leaving at most `2(r-1)` boundary factors per head and therefore ℓ¹ discrepancy at most
`4(r-1)`. Exact symbolic pump-head catalogues kill six families at `r=2` with norms `8`–`16` and
four more at `r=3` with norms `10`–`22`. The last family `l32-05` saturates the trigram norm bound,
but its forced endpoint types make a crossing `DDD` impossible while its head signature requires
one. Exact enumeration against all `21` bigram and `1,203` trigram boundary types independently
confirms the cut. Finite preperiod plus the stable `t=2k-q` cells cover every pump depth. Thus none
of the `23` `G3-S16` schemas can realize a prefix-cloaked physical fork; other kernel families and
the suffix orientation remain outside the result.

`G3-S25` closes the suffix orientation for the same `23` schemas. If the reduced fork were
`W·Lₖ/W·Rₖ`, internal trigrams of the common aligned address cancel and only its last two letters
affect the cloak junction. The complete contexts are `ε`, `DT`, and `TD`. On the physical
`yzxyx/xzyxy` side, internal block trigrams cancel and exact enumeration gives `1,243` possible
four-boundary discrepancy vectors. Every contextual target vector for every schema lies outside
that set. Pump depth zero is the sole preperiod; from depth one onward a further two-letter pump
adds the same internal factors and preserves all trigram junctions. Thus six symbolic cells per
family cover every depth. Combined with `G3-S24`, none of the `23` schemas realizes either
one-sided cloak orientation. The remaining explicit one-sided candidate was the odd relation.

`G3-S26` also closes the odd relation in both one-sided orientations. For a prefix cloak, the
formal `G3-S23` gate supplies a nonempty balanced suffix of length `q` with
`2(address_depth+q)<|Lₖ|`; the odd-family Parikh classification forces `q=|Lₖ|-3`, impossible
because `|Lₖ|≥29`. The two Lean theorems cover both assignments of the relation sides. For a
suffix cloak, exact trigram enumeration tests the three address junctions `ε/DT/TD` against the
complete `1,243`-vector physical boundary catalogue. The forward target signatures and their
negatives under reversal all miss. Depth zero already equals the stable positive-depth cell, and
two-letter locality makes this uniform in `k`. Every currently explicit infinite mixed-prime
kernel family is therefore dead as a one-sided cloak. Undiscovered relations, interleaved
address/cloak words, separate two-offset routing, and the complete endpoint converse remain.

`G3-S27` kills the first interleaving generalization. For fixed pieces
`P·expandAddress(u)·Q/R·expandAddress(u)·S`, equality on the empty address and `DT/TD` already
forces `action(P)=action(R)` and `action(Q)=action(S)`. Thus every raw-distinct uniform single-cut
comparator contains a genuine kernel pair wholly on one side of the cut. Exact two-adic and
five-adic slope formulas also show that action-equal mixed-prime words have equal length and
Parikh vector. Applied to the odd family with independently chosen side cuts, this forces the
cuts to coincide; the only proper balanced cut is `3`, where `DTT` and `TTD` have different
offsets. Only the two endpoint cuts remain, and `G3-S26` kills both. The odd family is now dead at
every single insertion position. Multi-cut or stateful interleaving, a new relation with proper
kernel subpairs, and separate two-offset routing remain.

`G3-S28` applies the generic endpoint theorem to all `23` pump schemas. Their prefix dilation-count
increments have exact finite-word lassos after at most two transient depths, so each further pump
inserts one zero-sum two-cell block at `p₀+2k`. Twelve blocks contain no zero. Eleven contain one,
creating one infinite balanced ladder. All `31` fixed balanced-prefix offset defects are nonzero;
every ladder has an exact pump-power prefix lasso, opposite `DT/TD` right extensions, and
`δₙ₊₁=(2/5)δₙ` from a checked affine fixed-point identity. Thus no
proper prefix action pair exists at any depth. `G3-S27` forces every single cut to an endpoint,
and `G3-S24/S25` kill those endpoints. Every currently explicit infinite kernel family is now
dead under uniform one-cut address interleaving. Multiple cuts, a restricted/stateful reader, a
new kernel geometry, and separate two-offset routing remain.

`G3-S29` classifies the first genuine multi-cut route. Five address probes force a uniform double
insertion to split into three affine kernel pairs. Prefix-kernel freedom leaves only two doubled
one-sided endpoints and the central sandwich `W·L·W/W·R·W`. Unlike the endpoints, the central
placement is an exact globally raw-distinct address comparator for every genuine affine kernel
pair. A physical reduced `bcbc` realization must satisfy `|W|<|x|+|y|` and `|toggle|<|L|`.
`G3-S30` supplies the exact audited boundary certificate for the explicit family corpus. The
complete `1,243`-trigram physical catalogue reduces `240` pump/address cells to three; all
fourteen logical fourgram refinements and their reverses miss the complete `93,463`-vector
physical catalogue. Factor locality makes the finite certificate uniform in pump depth. Thus
`G3-S24`–`S30` kill every uniform same-address double insertion in the `23` pump schemas and the
odd family. A new relation, different or stateful address segments, restricted production,
separate two-offset routing, and the arbitrary-word converse remain.

`G3-S31` removes arbitrary common contexts around the same explicit relations. Internal factors
of `P,Q` cancel in `Φᵣ(P·Lₖ·Q)−Φᵣ(P·Rₖ·Q)`, leaving finite suffix/prefix boundary cells even when
the contexts vary with pump depth. Trigrams reduce `2,352` forward cells to `72`; fourgrams leave
thirty-one forward cells. The eighteen oriented fourgram targets contain `698` exact physical
representative triples. Their complete `33,218` radius-five lifts yield `2,484` conditional
discrepancies, none of the `148` wrapper targets. Thus every one-context use of the `24` explicit
infinite relations is dead. Multi-window quotient derivations and new kernel relations remain.

`G3-S32` gives the exact-linear boundary of that factor method. For each base mixed-prime
relation separately and every `2≤r≤6`, the integer lattice generated by all contextual
`Φᵣ`-moves is the full coordinate-sum-zero lattice. The exact certificate enumerates the
complete `r−1` boundary contexts, deletes one augmentation coordinate, and obtains identity
Hermite normal form in all twenty-five cells; modular ranks over four prime fields are checked
independently. Hence every abelian-group-valued additive invariant at one certified factor width
is merely total factor count. This is an audited exact arithmetic result, not a Lean theorem;
nonlinear, mixed-width, stateful, boundary-aware, and radius-at-least-seven invariants remain.
For `G3-O20`, Lean proves the free-monoid tail law: if one fixed-boundary equation with stationary
left and right pump blocks holds at exponents `N` and `N+1`, it holds at every exponent `N+k`.
The proof uses only prefix comparability and left/right cancellation. This closes a unary
consecutive-zero Cayley-Hamilton shortcut, not the noncommuting positive-transition lower-bound
lane.

For `G3-O22`, Lean proves the fibre-span transport, inverse group-orbit edge, common-rank,
dimension dichotomy, rank-two kernel equality, and identity-orbit algebra over arbitrary fields.
The group-orbit conclusion is deliberately weaker than a positive-semigroup reduction: the
inverse linear equivalences used for reverse edges need not occur among the positive controls.
The context-free fixed-point algorithm for computing the triangle identity algebra is audited
outside Lean.

For `G3-O23`, Lean proves rank-one factorization, rectangular saturated-language collapse,
rank-two image compression, invertibility of every image sandwich, exact identity interleaving,
rational two-coordinate transport, the empty-language carrier, and the triangle carrier
dichotomy. The triangle's effective rank sieve and its at-most-one rational Borel-coset
formulation for the promised empty-or-singleton fibre are audited consequences, not Lean
declarations.

For `G3-O24`, Lean proves direct finiteness without choosing a matrix basis: multiplication by a
left inverse is surjective, finite dimension makes it injective, and cancellation yields the
reverse identity. Complete two-sided scalar-value contexts therefore cannot retain orientation.
For an arbitrary selected context set, zero equivalence also collapses when those contexts
separate elements up to nonzero scalar. Conversely, any context family distinguishing the
reverse product forces the forward product away from every nonzero scalar identity; an
asymmetric forward equivalence forces failure of global projective separation. The Lean theorem
does not assert that the directed S5 stable cone has this separation property.

For `G3-O25`, Lean proves the exact empty-word-safe factorization of every
`Y M₁ Y⋯Mₖ Y` through `im Y`; over a one-dimensional image it constructs one coefficient
function for all blocks and proves the ambient product is the scalar coefficient product times
`Y`. It also checks both explicit generators have rank two, their entries are positive,
`XX̄>I` entrywise, every nonnegative contextual deletion is strictly monotone under the stated
boundary condition, the two encoded blocks do not commute, and the published code scores follow
every lattice cover. No declaration claims zero-sensitive decoding or a positive `M₂(3)`
reduction.

For `R32-O22`, Lean proves every algebraic claim in the explicit obstruction: signed shear-word
evaluation, the power-of-three endpoint congruence, the CRT unit over composite moduli, an
all-positive-modulus projective hit, rational chamber inequalities, free-product injectivity,
trivial point stabilizer, and rational nonreachability. The strategic conclusion is confined to
the failure of residue-orbit nonmembership and of the corresponding all-congruence membership
criterion. It does not assert topological density at any local or adelic place, nor decide the
remaining Borel-coset shell.

The scheduled compiler introduces a separate source-width seam. Neary's published construction
sets `β = 10p`, where `p` is the simulated cyclic-tag program period. The fixed-width audit found
no universality theorem for the required binary deletion-width-three family. Cocke and Minsky
fix deletion width two only by allowing the alphabet to grow; the adjacent binary width-three
class remains unresolved in the located literature. The width-three Lean theorem is therefore
a conditional five-state reduction and an exact-rank result, not an established undecidable
cell. The sparse source stratum is nevertheless closed: Lean proves termination for every
coupled body containing at most one `c`, and therefore proves that any exact code-halting source
family must emit at least two `c` letters on some rejecting code. The adjacent two-`c` coupled
stratum is constructively decidable. Within the remaining separated seam,
`SeparatedTwoCOrbit.lean` proves that every body
`bb c bⁿ c bⁿ` with `n>0` and `n mod 3≠2` has a nonhalting coupled input by an exact periodic
macro. `SeparatedTwoCResidue.lean` proves that the complementary infinite class
`n≡8 (mod 9)` halts. `SeparatedTwoCCantor.lean` reduces residue five to an injective finite
defect map and proves that every `n≡5 (mod 9)` coupled input halts.
`SeparatedTwoCResidueTwo.lean` then proves halting in two of the three subresidues of the last
class, `n≡2,20 (mod 27)`, derives the surviving four-`c` reproduction macro, and proves the
further class `n≡11 (mod 81)` halts. `SeparatedTwoCDiagonal.lean` closes the two surviving
tail phases through a finite injective centered-division system and proves halting for every
`n≡2 (mod 3)`. Together with the exact periodic orbits for the other two residues, this
completes the coupled diagonal classification; the degenerate `n=0` source has a separately
checked two-state cycle. `SeparatedTwoCShear.lean` proves that every positive even body
`bᵖ c bʳ c bˢ` with `r≢2 (mod 3)` has the exact cycle
`c b^(s+(p+r+s)/2+1)`. It also proves that the coupled source reaches this cycle throughout the
unequal plane `p=3(r-s)+2`, `r≥s`; those sheared sources are nonhalting off middle phase two.
Within middle phase two, a four-active-`c` history proves halting when `r≡8 (mod 9)` and
`r-s≢2 (mod 3)`. A ten-active-`c` continuation enters the surviving shear phase and proves
halting when `r≡26 (mod 27)` and `r-s≡2,5 (mod 9)`. The other sheared middle-phase-two
residue pairs are further cut by a single six-active-`c` theorem: the matched pairs
`r=9k+3e+2`, `r-s=3u+e` for `e=0,1` halt whenever `k+2u+2e+2` is nonzero modulo three.
Two mixed-stroke six-active-`c` theorems cut the four phase-mismatched pairs. When
`r-s+e=3u+1`, the source halts for `k+u≡2 (mod 3)`; when `r-s=3u+2`, it halts for
`u≡e (mod 3)`. Every failed mismatch reaches an exact residual with one active `c` pair.
`SeparatedTwoCShearNucleus.lean` identifies all eight residual subphases as centered `D/T`
pair queues, proves their partial inverse-ternary map has a finite predecessor-free image gap,
and places both initial defect families inside it. Thus every one of the four mismatched pairs
halts. The matched joint class, residue-eight continuations, and coupled triples outside the
sheared plane remain open.
No declaration claims that the full two-`c` stratum is universal or decidable.

## Prior Formalizations

The public Lean corpus was audited on 2026-07-22 for an executable reduction chain. A usable
component had to provide a computable translation,
the required halting equivalence, a compatible license, and no admitted simulation theorem.
Name-level overlap was not enough.

| Development | Audited revision | Result | Reuse decision |
| --- | --- | --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/809c3fb3b5c8f5d7dace56e200b426187516535a/Mathlib/Computability) | `809c3fb3` (`v4.12.0`) | Proves noncomputability of code halting and interprets partial-recursive code by Turing machines | Adopt the code-halting theorem and verified TM compilers; reify the finitely supported result as one fixed finite machine locally. |
| [Wolfram TuringMachine](https://github.com/WolframInstitute/TuringMachine/tree/ff67008a07d37dee380567d5eeb556ed127759e7/Proofs/TagSystem) | `ff67008a` | Proves the one-hot two-tag to cyclic-tag step simulation | Use as an independent specification only. The repository has no stated license; its Turing-machine to two-tag simulation is an explicit hypothesis. |
| [UniversalityDB](https://github.com/WolframInstitute/UniversalityDB/tree/d4383c47b5db3a3673a7d88472409eb1bd912ff0) | `d4383c47` | Catalogues the Wolfram universality chain | Not adopted: the catalogue records the same missing Turing-machine to two-tag theorem. |
| [DiagonaLean](https://github.com/DiagonaLean/DiagonaLean/tree/28ed8223dcfb389c8c1b655521099500b7bc53af) | `28ed8223` | Formalizes substantial HALT, MPCP, PCP, and matrix-mortality semantics | Not adopted. Its `ManyOneReduces` permits an arbitrary function, `SDecidable` permits an arbitrary Boolean characteristic function, and the HALT-to-MPCP tile compiler is declared `noncomputable`; these statements do not supply the executable many-one reduction required here. The general compiler also retains machine-normalization side conditions. |
| [cslib](https://github.com/leanprover/cslib/tree/0268c49a549b093bf865fc6c66c96ae5412494fe/Cslib/Computability) | `0268c49a` | Supplies finite-state Turing-machine and unlimited-register-machine semantics | Potential semantic library only. No universality or halting-noncomputability bridge was present at the audited revision. |
| [Jacob Weightman's tag-system branch](https://github.com/jacobdweightman/mathlib4/tree/ec3a5db58c8d2f7222116101980787788a5bfc36/Mathlib/Computability) | `ec3a5db5` | Develops tag-system semantics and elementary dynamics | Not adopted: it has no universality compiler and contains admitted declarations. |
| [Coq Library of Undecidability Proofs](https://github.com/uds-psl/coq-library-undecidability/tree/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c) | `c7257b73` | Gives certified generic reductions through binary PCP | Proof blueprint only. It is Coq rather than Lean and its generic PCP instances do not preserve the four-generator bound. |
| [rule110-lean](https://github.com/novaspivack/rule110-lean/tree/cbbc170e48f254fcd822d10e759eecb4e359a943) | `cbbc170e` | Formalizes portions of Cook's Rule 110 simulation | Not adopted: its published status leaves the central simulation bridges as hypotheses and uses native evaluation certificates. |
| [dna-tiles](https://github.com/CharlesCNorton/dna-tiles/tree/0410cdf30e11da33678d9e1ae94c94cffbcc22ef) | `0410cdf3` | Defines Turing machines and cyclic tag systems in Rocq | Not adopted. Its claimed cyclic-tag completeness selects a trivially halting or looping system by classical excluded middle after asking whether the source machine halts. This proves an extensional existence statement, not a computable compiler. |

No audited public artifact supplied both specialized edges: an executable universal
source-to-two-tag compiler and Neary's cyclic-tag-to-restricted-binary-tag Table 2 compiler.
This project therefore retains mathlib's code-halting theorem and formalizes those translations
locally. This is a search result, not a claim that no unpublished or unindexed development exists.

## Mechanical Verification

```sh
./scripts/check.sh
```

Named targets select proof closures without compiling unrelated mathematics. For example,
`./scripts/check.sh m92` checks the dimension-nine endpoint, while
`./scripts/check.sh publication` checks only published proof roots, HTML, and the paper.
The default full gate discovers every library module, including files absent from root
aggregates. Lake shares compiled artifacts and successful audit receipts across worktrees;
see [Verification Targets](BUILDING.md) for the cache contract and clean reproduction.

The build treats warnings as errors, disables automatic implicit variables, enables mathlib's
strict syntax profile, runs every default environment linter, compares
`verification/axioms.txt` byte-for-byte, rejects proof escapes and strictness relaxations, runs
the typed finite falsifier, validates the HTML, checks reference-PDF identities, and reproduces
the manuscript PDF. The finite search independently checks bounded source words, compressed
coefficients, decoder coverage, and arbitrary four-matrix products. It is a transcription-error
detector, not part of the proof.
