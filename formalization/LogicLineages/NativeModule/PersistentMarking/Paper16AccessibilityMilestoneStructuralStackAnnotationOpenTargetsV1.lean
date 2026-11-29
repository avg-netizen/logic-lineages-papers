module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

/-! The physical intrinsic annotation reports at the original constructor edges. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons z)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def AnnotationAtomicTerms : Prop :=
  ∀ (F D : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty name : OTerm α),
    G B Γ (annType F D) ty ![namedTerm 0 ty name] ∧
    G B Γ (annType F D) ty ![namedTerm 1 ty name] ∧
    G B Γ (annType F D) ty ![typeLeafTerm ty]

def AnnotationHeadTerms : Prop :=
  ∀ (F D : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (h ty mark base extras : OTerm α),
    (G B Γ D ty ![h] → G B Γ (annType F D) ty ![ordinaryKey h base]) ∧
    G B Γ (annType F D) ty ![numberedTerm h ty mark base extras]

def AnnotationApplicationTerm : Prop :=
  ∀ (F D : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod fn arg : OTerm α),
    G B Γ (annType F D) cod ![auxiliaryTerm dom cod fn arg]

def AnnotationLambdaTerm : Prop :=
  ∀ (F D : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom child cod : OTerm α),
    G B Γ (annType F D) cod ![child] →
    G B Γ (annType F D) (rawCons dom cod) ![lambdaTerm dom child]

def AnnotationListCons : Prop :=
  ∀ (F D : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail ty tys : OTerm α),
    G B Γ (annType F D) ty ![head] →
    G B Γ (annArgs F D) tys ![tail] →
    G B Γ (annArgs F D) (rawCons ty tys) ![rawCons head tail]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1
