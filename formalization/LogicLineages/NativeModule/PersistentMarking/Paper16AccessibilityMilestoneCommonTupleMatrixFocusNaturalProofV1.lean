module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusStepProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen fcef5621fdaccffabfb782034adcd1a04c59b4c2568fc38b3a390d9c099e3758.
Original PA induction at the arbitrary physical object index. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusNaturalProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z varBind nextTerm)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusBaseProofV1 (exact_OpenMatrixFocusBase)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusStepProofV1 (exact_OpenMatrixFocusStep)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem allRows (bound : Program 3) (position : OTerm α) : D B Γ (focusRow bound position) := by
  let theta : Formula (α ⊕ Fin 1) := focusRow bound (.var (.inr 0))
  have hz : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,focusRowInstantiate,varBind] using exact_OpenMatrixFocusBase bound B α Γ
  have hs : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have next := exact_OpenMatrixFocusStep bound B (α ⊕ Fin 1) (theta :: Γ.map weaken)
      (.var (.inr (0 : Fin 1))) ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,focusRowSuccessor,nextTerm,FirstOrder.Language.Term.subst,Sum.elim_inr] using next
  obtain ⟨zero⟩ := hz
  obtain ⟨step⟩ := hs
  have got := Derivation.universalElimination (emb position) (natInduction theta zero step)
  simpa only [theta,focusRowInstantiate,varBind] using (Nonempty.intro got)

theorem exact_OpenMatrixFocusNatural : OpenMatrixFocusNatural := by
  intro bound B α Γ input depth position left right a b mappedLeft mappedRight ma mb focus leftRun rightRun aRun bRun
  let v : Fin 10 → OTerm α := ![input,depth,left,right,a,b,mappedLeft,mappedRight,ma,mb]
  obtain ⟨rule⟩ := focusRowUse bound position v (allRows bound position)
  obtain ⟨focus⟩ := focus
  obtain ⟨leftRun⟩ := leftRun
  obtain ⟨rightRun⟩ := rightRun
  obtain ⟨aRun⟩ := aRun
  obtain ⟨bRun⟩ := bRun
  exact ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction focus
    (Derivation.conjunctionIntroduction leftRun (Derivation.conjunctionIntroduction rightRun
      (Derivation.conjunctionIntroduction aRun bRun))))⟩
#print axioms exact_OpenMatrixFocusNatural
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusNaturalProofV1
