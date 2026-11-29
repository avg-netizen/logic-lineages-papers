module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `136c1870d30a055a6ecc757f08248f34df4643497863c7e4d7ec41ae5df9cc33`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1 (functionObserver)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headerRejectOfNot)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem probe (ctx dom cod arg f out : OTerm α)
    (read : D B Γ (programGraph (header 2 2) out ![f])) :
    D B Γ (programGraph lambdaBetaProbe out ![f,ctx,dom,cod,arg]) := by
  apply compositionValue (header 2 2) (fun _ : Fin 1 => .projection 0) out
    ![f,ctx,dom,cod,arg] ![f] read
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 0 ![f,ctx,dom,cod,arg]

theorem exact_OpenPositiveLambdaBetaGuard : OpenPositiveLambdaBetaGuard := by
  intro U L B α Γ ctx dom cod arg f selected
  let tape : Fin 5 → OTerm α := ![f,ctx,dom,cod,arg]
  let M := functionObserver U L
  let check := programGraph (header 2 2) (suc z) ![f]
  let value := suc selected
  let old := programGraph (guardedLambdaBetaObserver U L) value tape
  let plain := programGraph M value tape
  change D B Γ old ↔ D B Γ check ∧ D B Γ plain
  constructor
  · intro received
    have both : D B Γ (check ⊓ plain) := by
      apply formulaCases check
      · have accepted : Derivation B (check :: Γ) check := .hypothesis List.mem_cons_self
        have control := probe ctx dom cod arg f (suc z) ⟨accepted⟩
        have active := successorBranchElim lambdaBetaProbe (constantZero 5) M value z tape control
          (received.map (fun h => addHyp h check))
        exact active.map (fun h => .conjunctionIntroduction accepted h)
      · have declined := headerRejectOfNot 2 2 f
          (body := B) (Γ := check.not :: Γ) ⟨.hypothesis List.mem_cons_self⟩
        have control := probe ctx dom cod arg f z declined
        have failed := zeroBranchElim lambdaBetaProbe (constantZero 5) M value tape control
          (received.map (fun h => addHyp h check.not))
        obtain ⟨impossible⟩ := valueUnique (constantZero 5) value z tape failed (constantZeroValue tape)
        exact ⟨.explosion (sucNeZeroApply impossible)⟩
    exact ⟨both.map Derivation.conjunctionLeft,both.map Derivation.conjunctionRight⟩
  · rintro ⟨accepted,unguarded⟩
    exact successorBranchIntro lambdaBetaProbe (constantZero 5) M value z tape
      (probe ctx dom cod arg f (suc z) accepted) unguarded

#print axioms exact_OpenPositiveLambdaBetaGuard

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1
