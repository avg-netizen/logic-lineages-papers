module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackEmptyApplicationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Identity and preserved application under the actual empty branch.
Frozen target SHA-256 `6ec476ce3d153549885654e54e2c295ef7fbcc7383032ff645bde49d062ad750`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackEmptyApplicationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro zeroBranchElim)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance stackIdentity stackGuard)
open Paper16AccessibilityMilestoneStructuralStackEmptyApplicationTargetsV1

attribute [local irreducible] programGraph

theorem exact_StackInstanceAtZero : StackInstanceAtZero := by
  intro scalar core B α Γ e q r isZero
  let xs : Fin 3 → OTerm α := ![e,q,r]
  let fs : Fin 2 → Program 3 := ![.projection 1,.projection 2]
  have reads : ∀ i, G B Γ (fs i) (![q,r] i) xs :=
    fun i => Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 2 xs) (fun j => Fin.elim0 j)) i
  have ofZero : G B Γ (.projection 0) z xs :=
    outputTransport (.projection 0) e z xs isZero (projectionValue 0 xs)
  constructor
  · intro held
    have accepted := zeroBranchElim (.projection 0) stackIdentity
      (conjunction core (stackGuard scalar)) (suc z) xs ofZero held
    exact equalityOfAcceptance q r (compositionRecover equalityTest fs (suc z) xs ![q,r] accepted reads)
  · intro equal
    have accepted : G B Γ stackIdentity (suc z) xs :=
      compositionValue equalityTest fs (suc z) xs ![q,r] (equalityOfEqual q r equal) reads
    exact zeroBranchIntro (.projection 0) stackIdentity
      (conjunction core (stackGuard scalar)) (suc z) xs ofZero accepted

theorem exact_EmptyFrameApplication : EmptyFrameApplication := by
  intro scalar least seed B α Γ e x u q r I app isZero held accepted
  have equal := (exact_StackInstanceAtZero scalar _ B α Γ e q r isZero).mp held
  have fn : G B Γ I (suc z) ![e,x,x] :=
    (exact_StackInstanceAtZero scalar _ B α Γ e x x isZero).mpr ⟨refl x⟩
  have arg : G B Γ I (suc z) ![e,u,u] :=
    (exact_StackInstanceAtZero scalar _ B α Γ e u u isZero).mpr ⟨refl u⟩
  exact ⟨fn,arg,inputsTransport app (suc z) ![x,u,q] ![x,u,r]
    (fun i => Fin.cases ⟨refl x⟩ (Fin.cases ⟨refl u⟩ (Fin.cases equal (fun j => Fin.elim0 j))) i)
    accepted⟩

#print axioms exact_StackInstanceAtZero
#print axioms exact_EmptyFrameApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackEmptyApplicationProofV1
