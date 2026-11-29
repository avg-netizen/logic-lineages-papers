module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelLeastTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Frozen target SHA-256 `1bb220d92404a0c6b366cc0c4b23c45106821d84b446890fa6f4c61df9d41c09`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelObserverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelLeastTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenLambdaLeastObserverRead : OpenLambdaLeastObserverRead := by
  intro L B α Γ source ctx dom ty body value
  let xs : Fin 5 → OTerm α := ![body,source,ctx,ty,dom]
  let it := consOf (.projection 0) (constantZero 5)
  let fields := consOf (.projection 4) it
  let node := consOf (literal 5 2) fields
  let programs : Fin 3 → Program 5 := ![.projection 2,.projection 3,node]
  let values : Fin 3 → OTerm α := ![ctx,ty,lambdaTerm dom body]
  have saved : G B Γ it (rawCons body z) xs :=
    consOfGraph (.projection 0) (constantZero 5) body z xs (projectionValue 0 xs) (constantZeroValue xs)
  have pair : G B Γ fields (rawCons dom (rawCons body z)) xs :=
    consOfGraph (.projection 4) it dom (rawCons body z) xs (projectionValue 4 xs) saved
  have whole : G B Γ node (lambdaTerm dom body) xs :=
    consOfGraph (literal 5 2) fields (numeral 2) (rawCons dom (rawCons body z)) xs (literalGraph 2 xs) pair
  have reads (j : Fin 3) : G B Γ (programs j) (values j) xs :=
    Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs)
      (Fin.cases whole (fun k => Fin.elim0 k))) j
  exact ⟨fun h => compositionRecover L programs value xs values h reads,
    fun h => compositionValue L programs value xs values h reads⟩

#print axioms exact_OpenLambdaLeastObserverRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelObserverProofV1
