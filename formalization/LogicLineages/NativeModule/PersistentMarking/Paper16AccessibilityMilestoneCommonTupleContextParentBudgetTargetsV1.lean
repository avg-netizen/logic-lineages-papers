module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1

/-! Open the genuine owner cap and original budgets at the same selected
parent endpoints. All inequalities concern the original raw inputs. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentBudgetTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1 (StatBudgetReports)

def OpenActualContextParentBudget : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1) (K : List Ty),
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    let L := memoFilteredLeast C Base s
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r src dst : OTerm α) (goal : Formula α),
      D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
      D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cap W pathFuel keys rows : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        D B Δ (ltF (q.relabel j) cap) → D B Δ (ltF (r.relabel j) cap) →
        D B Δ (programGraph (statOwnerCap C s) cap
          ![addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j),
            addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j)]) →
        StatBudgetReports B Δ cap (ctx.relabel j) (numeral (statTypeCap K)) W pathFuel keys rows →
        D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentBudgetTargetsV1
