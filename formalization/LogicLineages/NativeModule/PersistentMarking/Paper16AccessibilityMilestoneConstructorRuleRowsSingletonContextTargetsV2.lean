module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonStepAssembleProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets

/-! A concrete bounded witness for the context rule with singleton base
or extras and a literal bottom child step at canonical raw endpoints. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralSingletonStepAssembleProof (singletonWitness)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalOriginalFirstHopCoreProof (literalAddress)
open NumberedWindowInternalScalarSingletonInductionProof (singletonCode)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def bottomRawWitness {α : Type} : OTerm α :=
  rawCons z (rawCons (rawCons (numeral 7) z) z)

def bottomChildPath {α : Type} (rawSource rawTarget : OTerm α) : OTerm α :=
  singletonCertificate rawTarget rawSource bottomRawWitness rawTarget

def singletonChild (coord : Program 1) : Program 1 :=
  applyUnary cellHead coord

def rawChild (coord : Program 1) : Program 1 :=
  applyUnary rawLeast (singletonChild coord)

/-- Code of the replacement witness, computed from the two constructor
endpoints. The list coordinates are used through their actual child cells. -/
def singletonBottomWitnessProgram (coord : Program 1) : Program 2 :=
  let q := atEndpoint (singletonChild coord) 1
  let r := atEndpoint (singletonChild coord) 0
  let u := atEndpoint (rawChild coord) 1
  let v := atEndpoint (rawChild coord) 0
  let z := constantZero 2
  let rawStep := consOf z (consOf (consOf (literal 2 7) z) z)
  let edge := consOf (literal 2 1) (consOf u (consOf v (consOf rawStep z)))
  let hop := consOf (literal 2 2) (consOf v (consOf edge z))
  let path := consOf hop z
  let row := consOf (literal 2 4) (consOf r (consOf q (consOf path z)))
  let inserted := consOf row z
  let removed := consOf q z
  consOf (literal 2 5) (consOf z (consOf removed (consOf inserted z)))

def singletonBottomFuel (coord : Program 1) : Program 2 :=
  .composition .succ (fun _ : Fin 1 => singletonBottomWitnessProgram coord)

def SingletonBottomFuelGraph : Prop :=
  ∀ (coord : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x' x ctx ty q r : OTerm α),
    let source := literalAddress ctx ty q
    let target := literalAddress ctx ty r
    let witness := singletonWitness source (bottomChildPath q r) target
    Nonempty (Derivation B Γ (unary coord (singletonCode source) x)) →
    Nonempty (Derivation B Γ (unary coord (singletonCode target) x')) →
    Nonempty (Derivation B Γ (programGraph (singletonBottomFuel coord) (suc witness) ![x',x]))

/-- The base or extras comparison at a literal bottom child step on
aligned singleton coordinates. Its fuel program is independent of an
externally supplied certificate or upper bound. -/
def SingletonBottomContextEarlier : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (coord : Program 1) (α : Type) (Γ : List (Formula α))
    (x' x ctx ty q r : OTerm α),
    let source := literalAddress ctx ty q
    let target := literalAddress ctx ty r
    let raw := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
    D A.presentation c Γ (unary coord (singletonCode source) x) →
    D A.presentation c Γ (unary coord (singletonCode target) x') →
    D A.presentation c Γ (carrierOn A c source) →
    D A.presentation c Γ (carrierOn A c target) →
    D A.presentation c Γ (unary A.contextGuard (suc z) ctx) →
    D A.presentation c Γ (unary A.typeGuard (suc z) ty) →
    D A.presentation c Γ (actualCalls raw A.least ctx ty q r q bottomRawWitness r) →
    D A.presentation c Γ (Accepted (multisetEarlier (dCore A.scalar A.path permutation)
      coord (singletonBottomFuel coord)) x' x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextTargetsV2
