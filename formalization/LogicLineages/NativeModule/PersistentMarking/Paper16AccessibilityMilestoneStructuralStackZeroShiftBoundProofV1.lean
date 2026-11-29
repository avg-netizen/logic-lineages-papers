module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The original bound leaf adds zero on the nonlocal branch.
Frozen target SHA-256 `f7a2489d265292e4aff26bc0d015c14efd0572de81bb4bfdc2c5be958332ad24`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (addZero congTerm congSuc)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (boundTermSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem eraseZero (ty index : OTerm α) :
    Nonempty (Derivation B Γ
      (eqn (suc (boundTerm ty (OrdinaryArithmetic.addTerm index z))) (suc (boundTerm ty index)))) := by
  have e := congTerm (boundTerm (ty.relabel Sum.inl) (.var (.inr 0)))
    (addZero (body := B) (Gamma := Γ) index)
  simp only [boundTermSubst,liftBind,varBind] at e
  exact ⟨congSuc e⟩

theorem exact_ZeroShiftBound : ZeroShiftBound := by
  intro B α Γ cutoff ty index
  let raw := boundTerm ty index
  let early := ltF index cutoff
  let goal := zeroTerm cutoff raw
  apply formulaCases early goal
  · have run := (exact_OpenMatrixShiftBound B α (early :: Γ) z cutoff ty index).1
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    change G B (early :: Γ) matrixShiftValue (suc raw) ![z,cutoff,raw]
    exact exact_MatrixValueAtBound matrixShiftBound B α (early :: Γ) z cutoff ty index raw run
  · let Δ := early.not :: Γ
    have late := notLessWeak (body := B) (Gamma := Δ) index cutoff
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have run := (exact_OpenMatrixShiftBound B α Δ z cutoff ty index).2 late
    have fixed := outputTransport matrixShiftBound
      (suc (boundTerm ty (OrdinaryArithmetic.addTerm index z))) (suc raw) ![z,cutoff,raw]
      (eraseZero ty index) run
    change G B Δ matrixShiftValue (suc raw) ![z,cutoff,raw]
    exact exact_MatrixValueAtBound matrixShiftBound B α Δ z cutoff ty index raw fixed

#print axioms exact_ZeroShiftBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftBoundProofV1
