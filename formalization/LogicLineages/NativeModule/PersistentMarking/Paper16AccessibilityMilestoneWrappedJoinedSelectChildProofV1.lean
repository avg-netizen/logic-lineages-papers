module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Frozen target SHA-256 721a0e4c78ff50152efa09be60b799ef2e31bd05fd53b38196815ddcba706455. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne afterPredecessor)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (typedChildLeast typedChildAddress childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1 (exact_GuardedChildLeastRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectAddress)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1 (exact_CoherentLexicalWindowTypeUnique)
open Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2 (OpenWindowTypeUnique)
open Paper16AccessibilityMilestoneWrappedJoinedSelectChildTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem leastAddressInput (L : Program 3) (ty : Nat) (ctx raw out : OTerm α)
    (held : D B Γ (programGraph L out ![ctx,numeral ty,raw])) :
    D B Γ (programGraph (typedChildLeast L ty) out ![ctx,raw]) := by
  unfold typedChildLeast
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  apply compositionValue L ![.projection 0,literal 2 ty,.projection 1] out xs ![ctx,numeral ty,raw] held
  exact fun slot => Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases (projectionValue 1 xs) (fun t => Fin.elim0 t))) slot

theorem exact_TypedSelectedAddress : TypedSelectedAddress := by
  intro L ty B α Γ ctx raw k held
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let t := typedChildLeast L ty
  have pred : D B Γ (programGraph predOne k ![suc k]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have selected : D B Γ (programGraph (afterPredecessor t) k xs) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro i
    obtain rfl := Fin.eq_zero i
    exact leastAddressInput L ty ctx raw (suc k) held
  apply compositionValue addressEmitter ![.projection 0,literal 2 ty,afterPredecessor t]
    (addressTerm ctx (numeral ty) k) xs ![ctx,numeral ty,k] (addressGraph ctx (numeral ty) k)
  exact fun slot => Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases selected (fun t => Fin.elim0 t))) slot

theorem exact_SelectAddressFromPhysicalLeast : SelectAddressFromPhysicalLeast := by
  intro L σ seed B α Γ ctx raw k xs context picked least
  subst ctx
  unfold selectAddress
  apply compositionValue (typedChildAddress L _) ![.projection 0,seed] _ xs ![xs 0,raw]
    (exact_TypedSelectedAddress L _ B α Γ (xs 0) raw k least)
  exact fun slot => Fin.cases (projectionValue 0 xs)
    (Fin.cases picked (fun t => Fin.elim0 t)) slot

private theorem scannedAddress (Q L : Program 3) (unique : OpenWindowTypeUnique Q)
    (types : List Nat) (ty : Nat) (listed : ty ∈ types)
    (ctx raw k : OTerm α)
    (typed : D B Γ (windowAt Q ctx (numeral ty) raw))
    (least : D B Γ (programGraph L (suc k) ![ctx,numeral ty,raw])) :
    D B Γ (programGraph (childAddress (guardedChildLeast Q L) types)
      (addressTerm ctx (numeral ty) k) ![ctx,raw]) := by
  let G := guardedChildLeast Q L
  let ret := addressTerm ctx (numeral ty) k
  induction types with
  | nil => simp at listed
  | cons head tail ih =>
    let test := typedChildLeast G head
    by_cases same : head = ty
    · subst head
      have chosen : D B Γ (programGraph G (suc k) ![ctx,numeral ty,raw]) :=
        (exact_GuardedChildLeastRows Q L B α Γ ![ctx,numeral ty,raw] k).2 ⟨typed,least⟩
      exact successorBranchIntro (typedChildLeast G ty) (childAddress G tail) (typedChildAddress G ty)
        ret k ![ctx,raw] (leastAddressInput G ty ctx raw (suc k) chosen)
        (exact_TypedSelectedAddress G ty B α Γ ctx raw k chosen)
    · have member : ty ∈ tail := by
        obtain h | h := List.mem_cons.mp listed
        · exact (same h.symm).elim
        · exact h
      let possible := windowAt Q ctx (numeral head) raw
      have no : D B Γ possible.not := by
        obtain ⟨eq⟩ := unique B α (possible :: Γ) ctx raw (numeral head) (numeral ty) hyp (wk typed)
        exact ⟨Derivation.implicationIntroduction (numeralNeApply head ty same eq)⟩
      let tape : Fin 3 → OTerm α := ![ctx,numeral head,raw]
      have noPick : D B Γ (programGraph G z tape) :=
        zeroBranchIntro (normalize Q) (constantZero 3) L z tape
          (normalizeReject Q tape no) (constantZeroValue tape)
      exact zeroBranchIntro test (childAddress G tail) (typedChildAddress G head) ret ![ctx,raw]
        (leastAddressInput G head ctx raw z noPick) (ih member)

theorem exact_OpenCoherentChildScanOfTypedLeast : OpenCoherentChildScanOfTypedLeast := by
  intro S K F Decl DA R TV HV fallback L s Pl V baseM Q _ headers types ty listed B α Γ ctx raw k typed least
  have unique := exact_CoherentLexicalWindowTypeUnique s F Decl DA R TV HV baseM
    (exact_UnitAuxSyntaxHeaders V TV headers)
  exact scannedAddress Q L unique types ty listed ctx raw k typed least

#print axioms exact_TypedSelectedAddress
#print axioms exact_SelectAddressFromPhysicalLeast
#print axioms exact_OpenCoherentChildScanOfTypedLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1
