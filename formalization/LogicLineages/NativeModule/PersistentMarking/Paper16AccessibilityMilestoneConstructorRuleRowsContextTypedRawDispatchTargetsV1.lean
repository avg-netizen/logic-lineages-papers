module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildOwnTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootCall rootTest)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)

/-- Genuine root and constructor-context cases on the same physical raw
execution. The contextual consumer keeps the typed pair, full frame guards,
strict witness descent and the exact child run of the original machine. -/
def OpenTypedConstructorOwnCases : Prop :=
  ∀ (P : Program 3) (Ann : Program 1) (h : Nat), h = 4 ∨ h = 5 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α) (goal : Formula α),
    let F := fullLambdaFallback (headOther (typedConstructorFrames Ann))
    D B Γ (unary cellHead (numeral h) q) →
    D B Γ (bit (ownRun P F) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (bit rootTest ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (rootCall P) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) →
    (∀ (tag kind arity slot : Nat) (kept : List Nat) (β : Type) (j : α → β)
      (Δ : List (Formula β)) (a k b : OTerm β),
      ConstructorFrameKind tag kind arity slot kept → (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (bit (frameWitness tag) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (frameFields kind arity kept) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 1 1) k ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (ltF k (w.relabel j)) → D B Δ (bit (ownRun P F) ![a,k,b]) →
      D B Δ (goal.relabel j)) → D B Γ goal

/-- Acceptance of exactly the selected raw AST exposes the actual
own-witness run and both original sets of endpoint window calls. -/
def OpenTypedStrictDualRawReports : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    let F := fullLambdaFallback (headOther (typedConstructorFrames Ann))
    let A := coveredMemoWindow C s rawBase rawT V
    let Z := strictSealedWindow C s base T
    D B Γ (programGraph (typedStrictDualRaw C s leaf Ann rawBase base rawT V T) (suc z) ![ctx,ty,q,w,r]) →
    D B Γ ((bit (ownRun P F) ![q,w,r] ⊓ (windowAt A ctx ty q ⊓ windowAt A ctx ty r)) ⊓
      (windowAt Z ctx ty q ⊓ windowAt Z ctx ty r))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1
