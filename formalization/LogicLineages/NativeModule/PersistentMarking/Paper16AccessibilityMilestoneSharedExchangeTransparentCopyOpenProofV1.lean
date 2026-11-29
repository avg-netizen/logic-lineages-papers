module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Frozen target SHA-256 `8689d2f7db76d337d5c11e6484546df0f701d24e1482ab4dae1ed8298502ab63`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (emitNumbered labelOutput markInput rootExpected positiveLabel)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (numberedSource)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readSource (f t k bs es : OTerm α) :
    let raw := labelOutput f t (suc k) bs es
    D B Γ (unary (nodeGood (literal 1 5) 5) (suc z) raw) ∧
      Reports B Γ raw cellTail [f,t,suc k,bs,es] :=
  packedNode (literal 1 5) (numeral 5) [f,t,suc k,bs,es] (literalGraph 5 ![_])

private theorem loweredAt (xs : Fin 3 → OTerm α) (k : OTerm α)
    (stamp : D B Γ (programGraph (frameSlot 2 0) (suc k) xs)) :
    D B Γ (programGraph (.composition predecessor ![frameSlot 2 0]) k xs) := by
  apply compositionValue predecessor ![frameSlot 2 0] k xs ![suc k] (predecessorSuccessor k)
  intro i
  obtain rfl := Fin.eq_zero i
  exact stamp

private theorem ownerAt (xs : Fin 3 → OTerm α) (domain : Nat) (f k bs es : OTerm α)
    (head : D B Γ (programGraph (frameSlot 0 0) f xs))
    (label : D B Γ (programGraph (.composition predecessor ![frameSlot 2 0]) k xs))
    (base : D B Γ (programGraph (frameSlot 3 0) bs xs))
    (extra : D B Γ (programGraph (frameSlot 4 0) es xs)) :
    D B Γ (programGraph (copyOwnerAt domain) (labelOutput f (numeral domain) k bs es) xs) := by
  let lowered : Program 3 := .composition predecessor ![frameSlot 2 0]
  have final := consOfGraph (frameSlot 4 0) (constantZero 3) es z xs extra (constantZeroValue xs)
  have before := consOfGraph (frameSlot 3 0) _ bs _ xs base final
  have withStamp := consOfGraph lowered _ k _ xs label before
  have withType := consOfGraph (literal 3 domain) _ (numeral domain) _ xs (literalGraph domain xs) withStamp
  have withHead := consOfGraph (frameSlot 0 0) _ f _ xs head withType
  exact consOfGraph (literal 3 5) _ (numeral 5) _ xs (literalGraph 5 xs) withHead

theorem exact_OpenCopyOwnerList : OpenCopyOwnerList := by
  intro B α Γ f t k bs es payload target domains source
  let xs : Fin 3 → OTerm α := ![source,payload,target]
  have parts := readSource (B := B) (Γ := Γ) f t k bs es
  have head := onTape _ 0 f xs parts.2.1
  have stamp := onTape _ 0 (suc k) xs parts.2.2.2.1
  have base := onTape _ 0 bs xs parts.2.2.2.2.1
  have extra := onTape _ 0 es xs parts.2.2.2.2.2.1
  have reduced := loweredAt xs k stamp
  induction domains with
  | nil => exact constantZeroValue xs
  | cons domain remaining ih =>
    exact consOfGraph (copyOwnerAt domain) (copyOwnerList remaining)
      (labelOutput f (numeral domain) k bs es) (copyOwnerListTerm f k bs es remaining)
      xs (ownerAt xs domain f k bs es head reduced base extra) ih

private theorem chooseRow (f g : Nat) (rows : List (Nat × Nat)) (xs : Fin 3 → OTerm α)
    (listed : (f,g) ∈ rows) (row : D B Γ (bit (copyReplayRow f g) xs)) :
    D B Γ (bit (copyReplayRows rows) xs) := by
  induction rows with
  | nil => cases listed
  | cons pair rest ih =>
    obtain ⟨left,right⟩ := pair
    let test := normalize (copyReplayRow left right)
    let pending := copyReplayRows rest
    let accept := literal 3 1
    change D B Γ (bit (branch test pending accept) xs)
    rcases List.mem_cons.mp listed with same | later
    · have selected : D B Γ (bit (copyReplayRow left right) xs) := by
        obtain ⟨leftEq,rightEq⟩ := Prod.mk.inj same
        simpa only [leftEq,rightEq] using row
      exact successorBranchIntro test pending accept (suc z) z xs
        (normalizeAccept (copyReplayRow left right) xs selected) (literalGraph 1 xs)
    · let goal := bit (branch test pending accept) xs
      have remaining := ih later
      apply optionGraphCases test xs goal
      · intro β j Δ keep no
        have judged := renameInto remaining j Δ keep
        change D B Δ ((programGraph pending (suc z) xs).relabel j) at judged
        simp only [programRename,sucRelabel,zRelabel] at judged
        simp only [goal,bit,programRename,sucRelabel,zRelabel]
        exact zeroBranchIntro test pending accept (suc z) _ no judged
      · intro β j Δ prior keep yes
        simp only [goal,bit,programRename,sucRelabel,zRelabel]
        exact successorBranchIntro test pending accept (suc z) prior _ yes
          (literalGraph 1 (fun i => (xs i).relabel j))

private theorem fieldCheck (p : Program 3) (value : Nat) (xs : Fin 3 → OTerm α)
    (held : D B Γ (programGraph p (numeral value) xs)) :
    D B Γ (bit (.composition equalityTest ![p,literal 3 value]) xs) := by
  let v : OTerm α := numeral value
  apply compositionValue equalityTest ![p,literal 3 value] (suc z) xs ![v,v] (equalitySelf v)
  intro i
  exact Fin.cases held (Fin.cases (literalGraph value xs) (fun k => Fin.elim0 k)) i

theorem exact_OpenTransparentCopyLeaf : OpenTransparentCopyLeaf := by
  intro S K V old f g B α Γ k bs es source target pair member left right
  let nf : OTerm α := numeral f
  let ng : OTerm α := numeral g
  let t : OTerm α := numeral (declaration g).1
  let ds := (declaration g).2
  let args := copyOwnerListTerm nf k bs es ds
  let xs : Fin 3 → OTerm α := ![source,copyPayload,target]
  have parsed := readSource (B := B) (Γ := Γ) nf t k bs es
  have head : D B Γ (programGraph (frameSlot 0 0) nf xs) := onTape _ 0 nf xs parsed.2.1
  have stored : D B Γ (programGraph (frameSlot 1 0) t xs) := onTape _ 0 t xs parsed.2.2.1
  have stamp : D B Γ (programGraph (frameSlot 2 0) (suc k) xs) := onTape _ 0 (suc k) xs parsed.2.2.2.1
  have base := exact_OpenCopyOwnerList B α Γ nf t k bs es copyPayload target ds
  have zero := consOfGraph (copyOwnerList ds) (constantZero 3) args z xs base (constantZeroValue xs)
  have bind := consOfGraph (literal 3 g) _ ng _ xs (literalGraph g xs) zero
  have out : D B Γ (programGraph (copyExpected g) target xs) :=
    consOfGraph (literal 3 4) _ (numeral 4) _ xs (literalGraph 4 xs) bind
  have selected : D B Γ (bit (rootExpected (copyExpected g)) xs) := by
    apply compositionValue equalityTest ![copyExpected g,.projection 2] (suc z) xs
      ![target,target] (equalitySelf target)
    intro i
    exact Fin.cases out (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) i
  have row : D B Γ (bit (copyReplayRow f g) xs) :=
    conjunctionAccept _ _ xs (fieldCheck (frameSlot 0 0) f xs head)
      (conjunctionAccept _ _ xs (fieldCheck (frameSlot 1 0) (declaration g).1 xs stored) selected)
  have choice := chooseRow f g (copyReplayPairs S K) xs pair row
  have headShape : D B Γ (bit numberedSource xs) := onTape _ 0 (suc z) xs parsed.1
  have positive : D B Γ (bit positiveLabel xs) := by
    apply compositionValue ltTest ![constantZero 3,frameSlot 2 0] (suc z) xs ![z,suc k]
      (acceptOfLess z (suc k) (zeroBelowSuccessor k))
    intro i
    exact Fin.cases (constantZeroValue xs) (Fin.cases stamp (fun k => Fin.elim0 k)) i
  have guarded : D B Γ (bit (transparentCopyCheck S K V) xs) :=
    conjunctionAccept _ _ xs (onTape V 0 (suc z) xs left)
      (conjunctionAccept _ _ xs (onTape V 2 (suc z) xs right)
        (conjunctionAccept _ _ xs headShape (conjunctionAccept _ _ xs positive choice)))
  have sourceMember : D B Γ (bit (copyRankSourceMember S K) xs) := by
    apply compositionValue (literalMember (fixed S K).window.2) ![frameSlot 0 0] (suc z) xs ![nf] member
    intro i
    obtain rfl := Fin.eq_zero i
    exact head
  change D B Γ (bit (branch (copyRankSourceMember S K) (old 3) (transparentCopyCheck S K V)) xs)
  exact successorBranchIntro (copyRankSourceMember S K) (old 3) (transparentCopyCheck S K V)
    (suc z) z xs sourceMember guarded

#print axioms exact_OpenCopyOwnerList
#print axioms exact_OpenTransparentCopyLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1
