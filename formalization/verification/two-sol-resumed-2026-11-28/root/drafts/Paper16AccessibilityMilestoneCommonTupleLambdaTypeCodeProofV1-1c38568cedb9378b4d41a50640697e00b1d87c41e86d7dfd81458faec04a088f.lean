module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! Frozen target SHA256e11e867e99e6f090a3be9ff14c2990e71fc65a285b7e7c17b659b7445593081e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc varBind)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm congSuc congTerm addZero addSucc)
open ID1Completion.InternalMultiplicationLawsProof (mulZero mulSucc mulSubst congAddRight)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def numeralAdd (m n : Nat) : Derivation B Γ
    (eqn (OrdinaryArithmetic.addTerm (numeral m) (numeral n)) (numeral (m+n))) := by
  induction n with
  | zero => exact addZero (numeral m)
  | succ n ih => exact trans (addSucc (numeral m) (numeral n)) (congSuc ih)

private def numeralMul (m n : Nat) : Derivation B Γ
    (eqn (OrdinaryArithmetic.mulTerm (numeral m) (numeral n)) (numeral (m*n))) := by
  induction n with
  | zero => exact mulZero (numeral m)
  | succ n ih =>
    exact trans (mulSucc (numeral m) (numeral n))
      (trans (congAddRight (numeral m) ih) (numeralAdd (m*n) m))

private def numeralPair (m n : Nat) : Derivation B Γ
    (eqn (pairTerm (numeral m) (numeral n)) (numeral (NumberedWindowPairAlgorithm.pair m n))) := by
  let template : OTerm (α ⊕ Fin 1) := OrdinaryArithmetic.mulTerm (.var (.inr 0)) (.var (.inr 0))
  have square := congTerm template (numeralAdd (B := B) (Γ := Γ) m n)
  simp only [template,mulSubst,varBind] at square
  exact trans (congAddRight (numeral m) square)
    (trans (congAddRight (numeral m) (numeralMul (m+n) (m+n)))
      (numeralAdd ((m+n)*(m+n)) m))

theorem exact_LiteralArrowTypeCode : LiteralArrowTypeCode := by
  intro B α Γ σ ρ
  let m := typeCode (formulaType σ)
  let n := typeCode (formulaType ρ)
  change D B Γ (eqn (suc (numeral (NumberedWindowPairAlgorithm.pair m n)))
    (suc (pairTerm (numeral m) (numeral n))))
  exact ⟨symm (congSuc (numeralPair m n))⟩

theorem exact_OpenArrowTypeCoordinates : OpenArrowTypeCoordinates := by
  intro B α Γ σ ρ dom cod given
  obtain ⟨g⟩ := given
  obtain ⟨value⟩ := exact_LiteralArrowTypeCode B α Γ σ ρ
  let d : OTerm α := numeral (typeCode (formulaType σ))
  let c : OTerm α := numeral (typeCode (formulaType ρ))
  have same : D B Γ (eqn (rawCons dom cod) (rawCons d c)) := ⟨trans g value⟩
  obtain ⟨left⟩ := canonicalCell (body := B) (Γ := Γ) dom cod
  obtain ⟨right⟩ := canonicalCell (body := B) (Γ := Γ) d c
  have hd : D B Γ (unary cellHead dom (rawCons dom cod)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight left)⟩
  have tl : D B Γ (unary cellTail cod (rawCons dom cod)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight left)⟩
  have hd' := headTransport cellHead dom (rawCons dom cod) (rawCons d c) Fin.elim0 same hd
  have tl' := headTransport cellTail cod (rawCons dom cod) (rawCons d c) Fin.elim0 same tl
  exact ⟨valueUnique cellHead dom d ![rawCons d c] hd'
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight right)⟩,
    valueUnique cellTail cod c ![rawCons d c] tl'
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight right)⟩⟩

#print axioms exact_LiteralArrowTypeCode
#print axioms exact_OpenArrowTypeCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeProofV1
