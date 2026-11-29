module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileNeutralSourceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

/-! Open recognition at the actual carrier fields.
Target SHA-256 `60a3fba1d4489c89d0df5ff30dad8df525271a0765d1ac6fa14295eb5ab50dcb`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue headTransport valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinement (atomSource storedType storedTypeFits)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawLeast rawResult)
open NumberedWindowInternalLiteralAuxProfileNeutralSourceProof (exact_OpenNeutralHeaderNotLambda)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRawTransport)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary packedBody)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (joinedWindowHalves baseValueAtNonAuxWindow)
open Paper16AccessibilityMilestoneRawDepthChildAtomTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject addOne)

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem literalHeadField (tag : Nat) (fields : List (OTerm α)) :
    D B Γ (unary cellHead (numeral tag) (rawCons (numeral tag) (packedBody fields))) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral tag) (packedBody fields)
  exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩

theorem exact_StoredAtomFromCarrierFields : StoredAtomFromCarrierFields := by
  intro s base T V TV baseM tag arity nonAux storedLaw B α Γ q ctx ty raw stored fields
    address heldHeader first packed window
  let prior := pairTerm (numeral tag) (packedBody fields)
  let actual := suc prior
  obtain ⟨row⟩ := address
  let values := Derivation.conjunctionRight (Derivation.conjunctionRight row)
  have rawAt : D B Γ (unary rawLeast raw q) := ⟨Derivation.conjunctionRight values⟩
  have tyAt : D B Γ (unary rawResult ty q) := ⟨Derivation.conjunctionLeft values⟩
  have good : D B Γ (unary addressGood (suc z) q) := ⟨Derivation.conjunctionLeft row⟩
  have strict := (joinedWindowHalves s base T V TV baseM ctx ty raw window).1
  have atLiteral := windowRawTransport _ ctx ty raw actual packed strict
  have head : D B Γ (unary cellHead (numeral tag) actual) := literalHeadField tag fields
  have noAux := headerReject tag 6 4 nonAux actual head
  have leaf := baseValueAtNonAuxWindow base T ctx prior ty noAux atLiteral
  have rawHeader := headTransport (header tag arity) (suc z) raw actual Fin.elim0 packed heldHeader
  have firstLiteral := headTransport (field 0) stored raw actual Fin.elim0 packed first
  have fit := storedLaw B α Γ ctx actual ty stored rawHeader firstLiteral leaf
  have checkedStored : D B Γ (unary storedType stored q) :=
    makeUnary (field 0) rawLeast stored q raw first rawAt
  have fits : D B Γ (unary storedTypeFits (suc z) q) := by
    apply compositionValue equalityTest ![rawResult,storedType] (suc z) ![q] ![ty,stored]
      (equalityOfEqual ty stored fit)
    intro i
    exact Fin.cases tyAt (Fin.cases checkedStored (fun k => Fin.elim0 k)) i
  have rootHeader : D B Γ (unary (applyUnary (header tag arity) rawLeast) (suc z) q) :=
    makeUnary (header tag arity) rawLeast (suc z) q raw heldHeader rawAt
  change D B Γ (unary (conjunction addressGood
    (conjunction (applyUnary (header tag arity) rawLeast) storedTypeFits)) (suc z) q)
  exact conjunctionAccept addressGood _ ![q] good
    (conjunctionAccept (applyUnary (header tag arity) rawLeast) storedTypeFits ![q] rootHeader fits)

theorem exact_PackedLambdaIsNonNeutral : PackedLambdaIsNonNeutral := by
  intro B α Γ q ctx ty raw fields address packed
  let H := atom neutralSource q
  let literal := rawCons (numeral 2) (packedBody fields)
  obtain ⟨same⟩ := packed
  have head := headTransport cellHead (numeral 2) literal raw Fin.elim0 ⟨symm same⟩
    (literalHeadField 2 fields)
  obtain ⟨row⟩ := address
  have least : D B Γ (unary rawLeast raw q) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight row))⟩
  have test : D B (H :: Γ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have fail := exact_OpenNeutralHeaderNotLambda q raw (numeral 2) test (addOne H least) (addOne H head)
  obtain ⟨bad⟩ := valueUnique equalityTest (suc z) z ![numeral 2,numeral 2]
    (equalitySelf (numeral 2)) fail
  exact ⟨Derivation.implicationIntroduction (sucNeZeroApply bad)⟩

#print axioms exact_StoredAtomFromCarrierFields
#print axioms exact_PackedLambdaIsNonNeutral

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomProofV1
