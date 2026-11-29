module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1

/-! Introduce the actual filtered least of a physical auxiliary seed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator childGuardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAuxProfileLeastProof (auxProfileTest)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def AuxiliaryChildLeastIntro : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod fn arg targetFn targetArg : OTerm α),
    let source := auxiliaryTerm dom cod fn arg
    let target := auxiliaryTerm dom cod targetFn targetArg
    G B Γ L (suc target) ![ctx,cod,source] →
    G B Γ auxProfileTest (suc z) ![source,suc target] →
    G B Γ (childGuardedLeast L) (suc target) ![ctx,cod,source]

def FilteredAuxiliaryLeastIntro : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod fn arg targetFn targetArg fClass aClass : OTerm α),
    let source := auxiliaryTerm dom cod fn arg
    let target := auxiliaryTerm dom cod targetFn targetArg
    G B Γ (childGuardedLeast L) (suc target) ![ctx,cod,source] →
    G B Γ (childGuardedLeast L) fClass ![ctx,rawCons dom cod,fn] →
    G B Γ (childGuardedLeast L) fClass ![ctx,rawCons dom cod,targetFn] →
    G B Γ (childGuardedLeast L) aClass ![ctx,dom,arg] →
    G B Γ (childGuardedLeast L) aClass ![ctx,dom,targetArg] →
    G B Γ (guardedLeast (headerLeast (fullAuxiliaryDecorator L))) (suc target) ![ctx,cod,source]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroTargetsV1
