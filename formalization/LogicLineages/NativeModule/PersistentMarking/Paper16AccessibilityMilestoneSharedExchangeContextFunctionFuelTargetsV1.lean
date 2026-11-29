module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildTargetsV2

/-! The original selected function frame reuses its actual earlier child
and reattaches a genuinely accepted function witness inside the same fuel. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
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
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
  (boundedContextBelow boundedContextOutput)

def OpenContextFunctionFuel : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1)
    (leaf : Nat → Program 3) (other : Program 3) (raw : Program 5) (B : Positive (Fin 1)),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let old := selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other)
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    (∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r])) →
    (∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r n cap bound frame : OTerm α),
    D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph chosenFrame (suc frame) ![q,w,r]) →
    D B Γ (TickAt P (fullLambdaFallback other) z (suc frame) q w r) →
    D B Γ (ltF q (suc n)) → D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) → D B Γ (boundedContextBelow Q raw w) →
    D B Γ (boundedContextOutput raw ctx ty q r bound)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFunctionFuelTargetsV1
