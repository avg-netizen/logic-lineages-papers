module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `9e878a91ec52602a6ee50ab452c26b6f1bb082a3b3db27928ca02b6c16e175c3`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRoundObservationSyntaxProof (observedRename)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1 (exact_KnownBetaArgumentObservation)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1 (exact_BetaObservationSwap)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1 (functionObserver singletonOutput)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1 (exact_OpenPositiveLambdaBetaGuard)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem actualSingleton (U : Program 2) (ctx dom cod arg f body out : OTerm α)
    (stored : D B Γ (unary (field 1) body f))
    (run : G B Γ U out ![arg,body]) :
    G B Γ (singletonOutput U) out ![f,ctx,dom,cod,arg] := by
  let tape : Fin 5 → OTerm α := ![f,ctx,dom,cod,arg]
  let selector : Program 5 := .composition (field 1) ![.projection 0]
  have selected : G B Γ selector body tape := by
    apply compositionValue (field 1) ![.projection 0] body tape ![f] stored
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 tape
  apply compositionValue U ![.projection 4,selector] out tape ![arg,body] run
  intro i
  exact Fin.cases (projectionValue 4 tape) (Fin.cases selected (fun j => Fin.elim0 j)) i

theorem exact_OpenPositiveLambdaBetaBodyReports : OpenPositiveLambdaBetaBodyReports := by
  intro U L B α Γ ctx dom cod arg f body selected goal stored guarded use
  let M := functionObserver U L
  have old := ((exact_OpenPositiveLambdaBetaGuard U L B α Γ ctx dom cod arg f selected).mp guarded).2
  apply optionGraphCases U ![arg,body] goal
  · intro β j Δ keep failed
    let c := ctx.relabel j
    let d := dom.relabel j
    let e := cod.relabel j
    let a := arg.relabel j
    let q := f.relabel j
    let b := body.relabel j
    let val := suc (selected.relabel j)
    let xs : Fin 5 → OTerm β := ![q,c,d,e,a]
    have fieldRead := renameInto stored j Δ keep
    have actual := renameInto old j Δ keep
    simp only [unaryRename] at fieldRead
    simp only [observedRename,sucRelabel] at actual
    simp only [binaryInputsRename] at failed
    have zero := actualSingleton U c d e a q b z fieldRead failed
    let choose := Program.composition L
      ![.projection 1,.projection 3,
        .composition NumberedWindowInternalFreshProbeDispatchProgram.predOne ![singletonOutput U] ]
    have nonBeta := zeroBranchElim (singletonOutput U) (constantZero 5) choose val xs zero actual
    obtain ⟨bad⟩ := valueUnique (constantZero 5) val z xs nonBeta (constantZeroValue xs)
    exact ⟨.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ image keep run
    let c := ctx.relabel j
    let d := dom.relabel j
    let e := cod.relabel j
    let a := arg.relabel j
    let q := f.relabel j
    let b := body.relabel j
    let val := suc (selected.relabel j)
    have fieldRead := renameInto stored j Δ keep
    have actual := renameInto old j Δ keep
    simp only [unaryRename] at fieldRead
    simp only [observedRename,sucRelabel] at actual
    simp only [binaryInputsRename] at run
    have argument := (exact_BetaObservationSwap U L B β Δ q c d e a val).mp actual
    have output := (exact_KnownBetaArgumentObservation U L B β Δ q c d e a b image val fieldRead run).mp argument
    exact use β j Δ image keep run output

#print axioms exact_OpenPositiveLambdaBetaBodyReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadProofV1
