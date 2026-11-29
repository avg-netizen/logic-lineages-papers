# Independent ordinal-analysis hull

The outstanding ordinal input is an actual ID1 norm bound and the identification of the
manuscript endpoint with the cited ordinal. `Paper16OrdinalSemanticsUniquenessProofV1` now
reduces the universal arithmetic interpretation interface to one concrete endpoint, but does
not prove that bound.

Pohlers, *Proof Theory* (2009), §9.3 Definition 9.3.5 and §9.4 Definition 9.4.1 describe
strongly-critical components, Cantorian closed hulls and closure under earlier collapse
values. The published text is available at
`projects/inverse/logic-lineages/collected-papers/text/2009-pohlers-proof-theory-the-first-step-into-impredicativity.txt`
(Definition 9.3.5 near line 8134; Definition 9.4.1 near 8477; norm bound 9.5.6 near 8902).

This first supplier constructs finite stages from `{0, Omega}` using addition, the ordinary
Mathlib Veblen operation and the supplied earlier values at arguments below `a`. The bounded
earlier-value wrapper returns zero outside that domain, which adds no element beyond the seed.
The targets assert that the union is closed under those operations, is their least closed
superset of the seeds, and is countable. These are concrete set-theoretic claims, with no
unproved closure class or norm bound as a field.

Checked continuation:

- `HullMissingProofV1`, receipt `1795856104393819035-16`, proves countable omission
  below omega-one and the least-missing/prefix laws. The witness is the countable
  supremum of successors in the countable part of the hull. This is the concrete
  countability argument behind Pohlers (9.17)–(9.18).
- `HullCollapseProofV1`, receipt `1795856155738656000-16`, defines the collapse by
  well-founded recursion and proves its equation, positivity, countable values,
  omitted-value/prefix laws and uniqueness.
- `HullOrderProofV1`, receipt `1795856523687867518-16`, proves cumulative hulls,
  weak monotonicity of this collapse, and strict comparison when an earlier index
  belongs to the later hull. These are the explicit analogues of (9.19)–(9.20).
- `HullCriticalProofV1` and `HullInitialProofV1`, receipt
  `1795856854360085406-16`, prove ordinary strong criticality (membership in the
  range of Mathlib's gamma function) and
  `recursiveHull omegaOne a ∩ Iio omegaOne = Iio (recursiveCollapse omegaOne a)`.
  The strong-critical proof uses the missing value, additive principal
  characterization and inverse Veblen coordinates. The initial-segment proof is
  induction on the actual finite hull stages. This is the explicit analogue of
  the transitivity calculation (9.21), for this concrete closure.
- `HullCofinalityProofV1` and `HullTowerProofV1`, receipt
  `1795858623675793611-17`, prove that a monotone cofinal index sequence has
  cumulative hull union and cofinal collapse values. The latter theorem is
  instantiated at the already checked actual Omega-power tower and its
  endpoint. Finite hull-stage induction gives the union, and the countable
  initial-segment theorem identifies the supremum of collapse values. The
  argument concerns this concrete collapse throughout.

All exact aliases above audit with only propext, Classical.choice and Quot.sound.
The current source hashes and native rows are recorded in root evidence.

Still required before any numbered adoption: the strongly-critical-component/source
closure equivalence, comparison with the manuscript's norm-controlled N_B-critical
collapse, its cited BH identification, and the proof-theoretic norm theorem.
Ordinary strong criticality is not the manuscript's N_B-critical class. These
hull lemmas alone do not close any numbered statement.


`Paper16OrdinalStrongCriticalSupportProofV1` passed on ThinkPad in
`1795863847122552681-2496630`, with only the three standard axioms.
For every actual ordinal a it constructs a finite set of strongly critical
ordinals at most a that suffices to generate a in every set containing zero
and closed under addition and ordinary Veblen. The proof uses actual ordinal
CNF with its finite natural coefficients, and strictly descending inverse
Veblen coordinates when a is a non-strongly-critical epsilon fixed point.
Finite support is extracted from those actual finite generation derivations.
The frozen target hash is
`8b1b73f469507349d6a60175fec8d20b4d53202641caf1da5c780abfcd70282b`.
This establishes finite generating support, not uniqueness/equality with the
canonical SC function from Pohlers 9.3.5; that reverse/source comparison and
the manuscript-specific collapse and norm obligations remain open.


Accepted at `1795871952265475903-2644128` (ThinkPad), standard3:
`Paper16OrdinalHullCriticalSourcesTargetsV1`, SHA
`10e76073f883bd3ed407ddaee5c36eae1ae39e015f0f6d21feb73adc57d44cee`,
freezes additive/Veblen factor extraction for actual strongly critical ordinals
and the exact strongly-critical source equation for the existing finite-stage
hull. A critical member must equal Omega or an earlier value at an argument
already in that same hull. Addition and Veblen cannot introduce a new critical
generator: if their result is critical, one input equals it. The proof uses
ordinary Gamma fixed-point and additive-principal facts and induction on actual
hull stages, following the component-closure direction relevant to Pohlers
9.3.5--9.3.6. It does not assert canonical SC equality, any N_B identification,
BH equality or a norm theorem. Its complete native row and proof hash are retained in root evidence.


Accepted locally at `1795871699723707822-16`, standard3:
`Paper16OrdinalNormalSupportTargetsV1`, SHA
`00eb749decb7d88b1e2a613746005b40b99e96d55271409752df5aa2b30b7881`,
defines a specific finite normalSupport by actual CNF exponents and inverse
Veblen coordinates, stopping at actual strongly critical leaves. The four
aliases assert zero/critical-root equations, criticality and bounds of every
member, and generation of the original ordinal in any addition/Veblen-closed
set containing that exact support. This upgrades the earlier existential
support to a named recursive function. Veblen support inclusion and strict omega-power support equality subsequently
passed locally in `1795872366580887596-16` under frozen
NormalSupportVeblenTargetsV1 SHA
`13a557c000bbd305ff949872e663c7cab02179bb0f9cfa0ad40d569b2bbe6775`.
Addition support inclusion and minimality subsequently passed, as recorded below. The published canonical SC identification remains to be completed.


NormalSupportAdditionProofV1 passed locally at 1795873618310180436-16,
standard3, target afc5d90150e5c8ae0eade95de5fbf38fa131bcc79950876b284b0e87ce046fbc.
Its actual CNF-sum exponent theorem and exact CNF support equation imply
normalSupport (a+b) is contained in the union of the input supports.
NormalSupportMinimalProofV1 passed on ThinkPad at
1795874705501731781-2701628, standard3, target
349a496459c0130d283effda0b429e2fd04a1cda5de5f57496cf001022c8db5c.
For finite strongly critical C, generation of a in every zero/addition/Veblen
closed set containing C is equivalent to normalSupport a being contained in C.
For the actual finite-stage hull, membership of x is equivalent to membership
of every component in normalSupport x, assuming Omega and every supplied
earlier value are strongly critical. Omega-one criticality is the next concrete
cutoff obligation; no N_B/BH or norm identification is claimed here.

Local continuation 28 November:

- OmegaCriticalProofV1,1795875208217536273-16, proves countability of
  each prefix below omega-one, strong criticality of the least ordinal
  missing from any countable zero/addition/Veblen-closed set, cofinality
  of countable strongly critical ordinals, and omega-one strong criticality.
  Target9f5fcc253c7b10c1b004e873699efeee74500dcdb2037cefeea52df009d07a69.
- RecursiveComponentsProofV2,1795875313633470740-25, instantiates the
  actual omega-one recursive hull without generator premises. It proves
  component closure and the exact source equation: each component is omega-one
  or a previous collapse at an index already in the same hull. V1 target
  failed on an ambiguous O abbreviation and is preserved; V2 fixes only that
  elaboration defect. Target44a5b9801be66db821e77f3741d153f07e660ce667965d5c008b6e7e68ea8f06.
- CanonicalSupportProofV1,1795875407394137159-16, proves all four
  recurrences of Pohlers9.3.5 for the named normalSupport and uniqueness
  among finite-set functions with those recurrences. Normal-form summands
  are the actual CNF pairs, with a positive finite coefficient repeating
  the same principal summand; union ignores that repetition. The proof
  establishes the exact strictly descending Veblen equation, the actual
  CNF principal-summand equation, and uniqueness by ordinal induction.
  This supplies the canonical component characterization, rather than only
  an existential/minimal support. Target44afd1bc07f79fc3950eb129ab710dfbf58ada270652f5dfdf521bca206d2246.

All aliases above pass with only propext,Classical.choice,Quot.sound.
The manuscript-specific N_B-critical class, equality of its norm-controlled
collapse with this actual component hull, the cited BH identification and
ID1 norm theorem still need proofs. These component results do not adopt
any of the five pending numbered statements.

Native comparison functions, all standard3:
NativeNfpProofV1 passed1795875883586403991-2731717 and equates the
actual full-prefix omega orbit to Mathlib nfp, with no normality assumption
for that equality; the actual fix operator is then the least fixed point above
its input for normal functions. CountableGammaProofV1 passed
1795875944607405734-2734089, giving countability of Gamma enumeration,
Veblen diagonal and exactly its countable critical range.
NativeGammaProofV1 passed1795876009061270808-2735806, constructing a
countable Veblen-diagonal function and showing its actual native fix is the
least strongly critical ordinal above the input; its value at omega is Gamma0.
NativeGammaOrbitProofV1 passed1795876166923577014-2739558: the full-prefix
orbit of that actual next-critical function starting from its value at omega
is exactly gamma at every countable index, and its ActualCollapse.Critical
class is exactly the countable ordinary strongly critical ordinals. Existence
of the diagonal function is proved, not a new supplier assumption. Its equality
with the manuscript B1 B0 Next remains open and is not asserted by these names.

Actual tower continuation, standard3:
AugmentedEnumProofV1 passed1795876550356224007-2749499: the zero-augmented
normal range enumeration g is normal, starts at zero, lies between F(a) and
F(a-1) in the precise g(a)<=F(a)<=g(a+1) sense, agrees with F at nonzero
limits, and has its positive fixed-point class when F ranges over limits.
NativeB0ProofV2 passed1795876719903633981-2754740: the actual base orbit
from the original NativeTowerTargets.zeroValue equals g, and the actual
B0 with canonical native fix sends a next-range function of F to the
least fixed point of F above the input, hence to the next range of deriv F.
V1 target's ambiguous zeroValue was detected before gating and preserved;
V2 explicitly names the original tower zero and changes no intended scope.
NativeB0VeblenProofV1 passed1795876851433297170-2758750, including the
actual Next=fix pow seed, the positive Veblen successor rule, and every
finite iterate of the exact B0 composite.
VeblenNextLimitProofV1 passed1795876964537334840-2761672: the genuine
countable supremum of next-range Veblen functions at indices1+b is the
least next range at a nonzero limit index. Range containment and Veblen
normality prove closure; no calibration field supplies it.
NativeB0TransfiniteProofV1 passed1795877082749353172-2766041: the actual
full-prefix FUNCTION-SPACE orbit of B0 from Next is next-range Veblen
at1+a for every countable a. Its evaluation at the original zero is
veblen(1+a)0. The actual original pointwise supremum handles the limit case.
NativeNBGammaProofV1 is now queued to use this diagonal and the exact
B1 equation; its N_B identity remains a candidate until its native gate passes.
