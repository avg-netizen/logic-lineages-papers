module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 07b97b8e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination addHyp)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalTagArithmeticSupportProof (addZero addSucc congSuc symm trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipSupportProof (memberToChoices)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalChoices)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (impI mp hyp)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapTargetsV1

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

private theorem memLeSum (xs : List Nat) (x : Nat) (member : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at member
  | cons a tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp only [List.sum_cons]
      omega
    · have small := ih later
      simp only [List.sum_cons]
      omega

private def numeralAdd (a b : Nat) :
    Derivation B Γ (eqn (add (numeral a) (numeral b)) (numeral (a+b))) := by
  induction b with
  | zero => exact addZero (numeral a)
  | succ b prev =>
    rw [Nat.add_succ]
    change Derivation B Γ (eqn (add (numeral a) (suc (numeral b))) (suc (numeral (a+b))))
    exact trans (addSucc (numeral a) (numeral b)) (congSuc prev)

theorem exact_OpenStatTypeCap : OpenStatTypeCap := by
  intro K B α Γ ty listed
  let codes := K.map encodeTy
  let cap := statTypeCap K
  apply mp (finiteCases codes ty (ltF ty (suc (numeral cap))) ?_) (memberToChoices codes ty listed)
  intro code legal
  let gap := cap - code
  let P := eqn ty (numeral code)
  let G := P :: Γ
  have le : code ≤ cap := memLeSum codes code legal
  have same : code + (gap+1) = cap+1 := by dsimp [gap]; omega
  have numeric : D B G (ltF (numeral code) (suc (numeral cap))) := by
    apply actualOriginalOrderIntroduction B α G (numeral code) (suc (numeral cap)) (numeral gap)
    rw [onEquality]
    have row := numeralAdd (B := B) (α := α) (Γ := G) code (gap+1)
    rw [same] at row
    exact ⟨row⟩
  obtain ⟨rule⟩ := numeric
  obtain ⟨observed⟩ := (show D B G (eqn ty (numeral code)) from hyp)
  exact impI ⟨orderLeft _ (symm observed) rule⟩

#print axioms exact_OpenStatTypeCap

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1
