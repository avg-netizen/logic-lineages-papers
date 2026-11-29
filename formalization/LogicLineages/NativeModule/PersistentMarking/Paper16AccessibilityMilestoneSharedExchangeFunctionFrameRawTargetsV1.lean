module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaTypedRawCasesProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionFrameInversionProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralContextChildOwnProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowTargetsV1

/-! Positive physical function frames produce the original same-context
typed child with a genuinely smaller subordinate certificate. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm functionWitnessTerm)

def OpenFunctionFrameTypedRaw : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (leaf : Nat → Program 3) (other : Program 3),
    let old := selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other)
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r frame : OTerm α) (goal : Formula α),
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph chosenFrame (suc frame) ![q,w,r]) →
      D B Γ (TickAt P (fullLambdaFallback other) z (suc frame) q w r) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom cod fn arg child dst : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        D B Δ (eqn (q.relabel j) (auxiliaryTerm dom cod fn arg)) →
        D B Δ (eqn (r.relabel j) (auxiliaryTerm dom cod dst arg)) →
        D B Δ (eqn (ty.relabel j) cod) →
        D B Δ (eqn (w.relabel j) (functionWitnessTerm child)) →
        D B Δ (ltF child (w.relabel j)) →
        D B Δ (windowAt Q (ctx.relabel j) (rawCons dom cod) fn) →
        D B Δ (windowAt Q (ctx.relabel j) (rawCons dom cod) dst) →
        D B Δ (windowAt Q (ctx.relabel j) dom arg) →
        D B Δ (programGraph old (suc z) ![ctx.relabel j,rawCons dom cod,fn,child,dst]) →
        D B Δ (goal.relabel j)) →
      D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawTargetsV1
