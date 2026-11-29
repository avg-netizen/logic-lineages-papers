module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Frozen target 22be1090. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination addHyp)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipSupportProof (memberToChoices)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalChoices)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (mp hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectChildProofV1 (exact_OpenCoherentChildScanOfTypedLeast)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem finiteCases (codes : List Nat) (candidate : OTerm α) (goal : Formula α)
    (branches : ∀ code ∈ codes, D B Γ ((eqn candidate (numeral code)).imp goal)) :
    D B Γ ((literalChoices codes candidate).imp goal) := by
  revert branches
  induction codes with
  | nil =>
    intro _
    exact ⟨Derivation.implicationIntroduction (Derivation.explosion (Derivation.hypothesis List.mem_cons_self))⟩
  | cons head tail ih =>
    intro branches
    obtain ⟨single⟩ := branches head List.mem_cons_self
    obtain ⟨others⟩ := ih (fun code listed => branches code (List.mem_cons_of_mem head listed))
    exact ⟨Derivation.implicationIntroduction (disjunctionElimination
      (Derivation.hypothesis List.mem_cons_self) (addHyp single _) (addHyp others _))⟩

theorem exact_OpenStatChildAddress : OpenStatChildAddress := by
  intro S K F Decl DA R TV HV fallback L s Pl V baseM Q decl headers
    types B α Γ ctx ty raw k listed member selected
  let P := childAddress (guardedChildLeast Q L) types
  let goal := programGraph P (addressTerm ctx ty k) ![ctx,raw]
  apply mp (finiteCases types ty goal ?_) (memberToChoices types ty listed)
  intro code legal
  let n : OTerm α := numeral code
  let H := eqn ty n
  let G := H :: Γ
  have eq : D B G (eqn ty n) := hyp
  have tapes (i : Fin 3) : D B G (eqn (![ctx,ty,raw] i) (![ctx,n,raw] i)) :=
    Fin.cases ⟨refl ctx⟩ (Fin.cases eq (Fin.cases ⟨refl raw⟩ (fun j => Fin.elim0 j))) i
  have typed : D B G (windowAt Q ctx n raw) := by
    unfold windowAt windowTape
    exact inputsTransport Q (suc z) ![ctx,ty,raw] ![ctx,n,raw] tapes (wk member)
  have least := inputsTransport L (suc k) ![ctx,ty,raw] ![ctx,n,raw] tapes (wk selected)
  have read := exact_OpenCoherentChildScanOfTypedLeast S K F Decl DA R TV HV fallback L decl headers
    types code legal B α G ctx raw k typed least
  have address := exact_PackedEndpointCongruence B α G 3 [ctx,n,k] [ctx,ty,k]
    (.cons ⟨refl ctx⟩ (.cons (eq.map symm) (.cons ⟨refl k⟩ .nil)))
  obtain ⟨done⟩ := outputTransport P (addressTerm ctx n k) (addressTerm ctx ty k) ![ctx,raw] address read
  exact ⟨Derivation.implicationIntroduction done⟩

#print axioms exact_OpenStatChildAddress

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1
