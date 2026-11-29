module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationStepPeelSupportProof (queryCases)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenFAbsRelativeQueries : OpenFAbsRelativeQueries := by
  intro m n P B α Γ xs goal use
  let prod : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let read (i : Fin n) (k : Fin m) : Program (n*m) := .projection (prod (i,k))
  let tape (x : Fin (n*m)) : OTerm α := xs (prod.symm x).1 (prod.symm x).2
  let queries (i : Fin n) : Program (n*m) := .composition (P i) (read i)
  apply queryCases queries tape goal
  intro β j out Δ keep held
  apply use β j Δ out keep
  intro i
  let current (k : Fin (n*m)) : OTerm β := (tape k).relabel j
  apply compositionRecover (P i) (read i) (out i) current (fun k => (xs i k).relabel j) (held i)
  intro k
  simpa only [read,current,tape,Equiv.symm_apply_apply] using
    (projectionValue (body:=B) (Gamma:=Δ) (prod (i,k)) current)

#print axioms exact_OpenFAbsRelativeQueries

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
