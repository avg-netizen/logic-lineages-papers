module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The binder case reads both actual source annotations and uses the smaller body pair at depth plus one. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel z zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardLambda)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageProofV1 (exact_OpenExchangeLambdaImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1 (exact_PreviousExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1 (exact_ExchangeChooseMatrixPair)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
  (packedEndpointRename termImageFrameRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lambdaRename {β : Type} (dom q : OTerm α) (j : α → β) :
    (lambdaTerm dom q).relabel j = lambdaTerm (dom.relabel j) (q.relabel j) := by
  exact packedEndpointRename 2 [dom,q] j

private theorem annotationPair (Ann : Program 1) (q r : OTerm α) (goal : Formula α)
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (c d : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ Ann c ![q.relabel j] → G B Δ Ann d ![r.relabel j] → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases Ann ![q] goal
  intro β j Δ c keep left
  simp only [inputsRename] at left
  apply programCases Ann ![r.relabel j] (goal.relabel j)
  intro γ k Θ d stay right
  simp only [inputsRename] at right
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have left' := exchangeImageFork k Θ stay left
  change D B Θ ((NumberedWindowInternalSparsePathEnvelopeTargets.unary Ann c (q.relabel j)).relabel k) at left'
  simp only [exchangeImageUnaryRename,Term.relabel_relabel] at left'
  have right' : G B Θ Ann d ![r.relabel m] := by
    simpa only [m,Term.relabel_relabel] using right
  rw [formulaRelabelComposition]
  exact next γ m Θ (c.relabel k) d all left' right'

theorem exact_ExchangeLambdaImageStep (P : ExchangeImagePrograms)
    (input depth dom dom' q r l right : OTerm α)
    (src : TermImageStepInput P B Γ input depth (lambdaTerm dom q) (lambdaTerm dom' r) l right) :
    D B Γ (rawExchangeImage (imageExchange P true) l right) := by
  let goal := rawExchangeImage (imageExchange P true) l right
  apply exact_ExchangeChooseMatrixPair true P.bound input (suc depth) q r goal
  intro β j Δ x y keep mx my
  let q' := q.relabel j
  let r' := r.relabel j
  apply annotationPair P.annotation q' r' (goal.relabel j)
  intro γ k Θ c e stay aq ar
  let m := k ∘ j
  let f := q.relabel m
  let g := r.relabel m
  let d := dom.relabel m
  let d' := dom'.relabel m
  let i := input.relabel m
  let n := depth.relabel m
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have here := termImageFrameRename m Θ all src
  simp only [lambdaRename] at here
  have aa : G B Θ P.annotation c ![f] := by simpa only [f,m,q',Term.relabel_relabel] using aq
  have ab : G B Θ P.annotation e ![g] := by simpa only [g,m,r',Term.relabel_relabel] using ar
  obtain ⟨sl⟩ := (exact_GuardLambda P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ d f c aa).mp here.leftSyntax
  obtain ⟨sr⟩ := (exact_GuardLambda P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ d' g e ab).mp here.rightSyntax
  have lx := exchangeImageFork k Θ stay mx
  have ry := exchangeImageFork k Θ stay my
  simp only [Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1.matrixColumnReportRename,
    sucRelabel,Term.relabel_relabel] at lx ry
  obtain ⟨lo,ro,success⟩ := exact_OpenExchangeLambdaImage P.head P.declaration rawExchangeBag P.bound
    B γ Θ i n d d' f g (x.relabel k) (y.relabel k) here.source lx ry
    (fun smaller child left rightRun => exact_PreviousExchangeImage P true _ f g i (suc n)
      (x.relabel k) (y.relabel k) smaller here.earlier
      ⟨.conjunctionRight (.conjunctionRight sl)⟩ ⟨.conjunctionRight (.conjunctionRight sr)⟩ child left rightRun)
  simp only [formulaRelabelComposition,goal,exchangeImageResultRename,Term.relabel_relabel]
  exact exact_ExchangeImageResult (imageExchange P true) true P.bound i n (lambdaTerm d f) (lambdaTerm d' g)
    _ _ (l.relabel m) (right.relabel m) lo ro here.leftRun here.rightRun success

#print axioms exact_ExchangeLambdaImageStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaStepProofV1
