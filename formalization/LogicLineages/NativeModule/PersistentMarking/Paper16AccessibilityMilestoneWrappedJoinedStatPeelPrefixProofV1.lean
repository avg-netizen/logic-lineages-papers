module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! Frozen target SHA-256 2799bba6073e102cb910a41c30c12aa6363fb2df252cb98d725b8ae229f20514. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (orLeft)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalControlGraphSupportProof (emptyRename)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn z suc zRelabel sucRelabel eqnRelabel varBind)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc natInduction)
open SourceComputabilityFormulaSupportProof (allOne)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesProofV1 (exact_OpenStatPeelCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1 (exact_OpenStatPeelTerminalRead)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveSelector {β : Type} (p : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 1)
    (out code : OTerm α) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (h : D B Γ (unary p out code)) : D B Δ (unary p (out.relabel j) (code.relabel j)) := by
  simpa only [exchangeImageUnaryRename] using renameInto h j Δ keep

private theorem wrapRetape (binders leaf old new : OTerm α) (e : D B Γ (eqn old new))
    (held : D B Γ (statLambdaWrapGraph old binders leaf)) :
    D B Γ (statLambdaWrapGraph new binders leaf) :=
  outputTransport statLambdaWrap old new (Fin.cons binders (Fin.cons leaf Fin.elim0)) e held

private theorem emptyPrefix (q r a b : OTerm α)
    (left : D B Γ (eqn q a)) (right : D B Γ (eqn r b)) : D B Γ (hasPeelPrefix q r a b) := by
  have nil := (exact_StatLambdaWrapRows B α Γ).1
  exact providePrefix q r a b z
    (andI (wrapRetape z a a q (left.map symm) (nil a))
      (wrapRetape z b b r (right.map symm) (nil b)))

private theorem qRename {β : Type} (q d a : OTerm α) (j : α → β) :
    (eqn q (lambdaTerm d a)).relabel j =
      eqn (q.relabel j) (lambdaTerm (d.relabel j) (a.relabel j)) := by
  simp only [eqnRelabel,lambdaRename]

private theorem prependBinder (q r a b d u v : OTerm α)
    (left : D B Γ (eqn q (lambdaTerm d u))) (right : D B Γ (eqn r (lambdaTerm d v)))
    (tail : D B Γ (hasPeelPrefix u v a b)) :
    D B Γ (hasPeelPrefix q r a b) := by
  let goal := hasPeelPrefix q r a b
  apply prefixCases u v a b goal tail
  intro β j Δ binders keep data
  apply programCases consCode (Fin.cons (d.relabel j) (Fin.cons binders Fin.elim0)) (goal.relabel j)
  intro γ k Ω out stay made
  simp only [consTermRename,emptyRename] at made
  let dd := (d.relabel j).relabel k
  let qq := (q.relabel j).relabel k
  let rr := (r.relabel j).relabel k
  let aa := (a.relabel j).relabel k
  let bb := (b.relabel j).relabel k
  let uu := (u.relabel j).relabel k
  let vv := (v.relabel j).relabel k
  let inner := binders.relabel k
  have cell : D B Ω (consGraph out dd inner) := made
  have l := renameInto (andL data) k Ω stay
  have r := renameInto (andR data) k Ω stay
  change D B Ω ((statLambdaWrapGraph (u.relabel j) binders (a.relabel j)).relabel k) at l
  change D B Ω ((statLambdaWrapGraph (v.relabel j) binders (b.relabel j)).relabel k) at r
  rw [statLambdaWrapRename] at l r
  have lEq := renameInto (renameInto left j Δ keep) k Ω stay
  have rEq := renameInto (renameInto right j Δ keep) k Ω stay
  simp only [qRename] at lEq rEq
  have build := (exact_StatLambdaWrapRows B γ Ω).2
  have first := build out dd inner aa uu cell l
  have second := build out dd inner bb vv cell r
  have proved := providePrefix qq rr aa bb out
    (andI (wrapRetape out aa (lambdaTerm dd uu) qq (lEq.map symm) first)
      (wrapRetape out bb (lambdaTerm dd vv) rr (rEq.map symm) second))
  simpa only [goal,peelPrefixRename] using proved

private theorem fulfill (fuel q r start stop a b : OTerm α) (ih : D B Γ (peelPrefixRow fuel))
    (cell : D B Γ (consGraph start q r))
    (walk : D B Γ (programGraph statPeelIterate stop ![fuel,start]))
    (head : D B Γ (unary headCode a stop)) (tail : D B Γ (unary tailCode b stop)) :
    D B Γ (hasPeelPrefix q r a b) :=
  mp (mp (mp (mp (rowUse fuel q r start stop a b ih) cell) walk) head) tail

private theorem base : D B Γ (peelPrefixRow (z : OTerm α)) := by
  apply rowIntro
  intro β j Δ q r start stop a b _
  simp only [peelPrefixClause,zRelabel]
  apply impI
  apply impI
  apply impI
  apply impI
  let Ω := unary tailCode b stop :: unary headCode a stop ::
    programGraph statPeelIterate stop ![z,start] :: consGraph start q r :: Δ
  have atZero := exact_OpenStatPeelTerminalRead B β Ω q r start stop z a b
    (wk (wk (wk hyp))) (wk (wk hyp)) (wk hyp) hyp ⟨orLeft (refl z)⟩
  exact emptyPrefix q r a b atZero.1 atZero.2

private theorem successorAt (n q r start stop a b : OTerm α)
    (ih : D B Γ (peelPrefixRow n)) (cell : D B Γ (consGraph start q r))
    (walk : D B Γ (programGraph statPeelIterate stop ![suc n,start]))
    (head : D B Γ (unary headCode a stop)) (tail : D B Γ (unary tailCode b stop)) :
    D B Γ (hasPeelPrefix q r a b) := by
  let goal := hasPeelPrefix q r a b
  apply exact_OpenStatPeelCases B α Γ q r start stop (suc n) a b goal cell walk head tail
  · intro β j Δ _ l r'
    rw [peelPrefixRename]
    exact emptyPrefix (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) l r'
  · intro β j Δ prev d u v next keep nEq l r' nextCell suffix
    let endCode := stop.relabel j
    let na := n.relabel j
    have atFuel : D B Δ (eqn na prev) := by
      rw [sucRelabel] at nEq
      exact nEq.map cancelSuc
    have aligned : D B Δ (programGraph statPeelIterate endCode ![na,next]) :=
      inputsTransport statPeelIterate endCode ![prev,next] ![na,next]
        (fun i => Fin.cases (atFuel.map symm) (Fin.cases ⟨refl next⟩ (fun k => Fin.elim0 k)) i) suffix
    have earlier := renameInto ih j Δ keep
    rw [peelPrefixRowRename] at earlier
    have sub := fulfill na u v next endCode (a.relabel j) (b.relabel j) earlier nextCell aligned
      (moveSelector headCode a stop j Δ keep head) (moveSelector tailCode b stop j Δ keep tail)
    rw [peelPrefixRename]
    exact prependBinder (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) d u v l r' sub

private theorem successorRow :
    D B (peelPrefixRow (.var (.inr (0 : Fin 1))) :: Γ.map weaken)
      (successorInstance (peelPrefixRow (.var (.inr (0 : Fin 1))))) := by
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let P := peelPrefixRow n
  let G := P :: Γ.map weaken
  change D B G (successorInstance (peelPrefixRow n))
  rw [peelPrefixRowSuccessor]
  change D B G (peelPrefixRow (suc n))
  apply rowIntro
  intro β j Δ q r start stop a b keep
  have inherited : D B G P := hyp
  have ih := renameInto inherited j Δ keep
  rw [peelPrefixRowRename] at ih
  simp only [peelPrefixClause,sucRelabel]
  apply impI
  apply impI
  apply impI
  apply impI
  exact successorAt (n.relabel j) q r start stop a b
    (wk (wk (wk (wk ih)))) (wk (wk (wk hyp))) (wk (wk hyp)) (wk hyp) hyp

set_option maxHeartbeats 780000 in
theorem exact_OpenStatPeelCommonPrefix : OpenStatPeelCommonPrefix := by
  intro B α Γ fuel q r start stop a b cell walk hd tl
  let P := peelPrefixRow (.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))
  have zeroCase : D B Γ (instantiate P (emb z)) := by
    change D B Γ (instantiate (peelPrefixRow (.var (.inr (0 : Fin 1)))) (emb z))
    rw [peelPrefixRowInstantiate]
    exact base
  obtain ⟨hz⟩ := zeroCase
  obtain ⟨hs⟩ := successorRow (B := B) (Γ := Γ)
  have induction := natInduction P hz hs
  have row : Derivation B Γ (instantiate (peelPrefixRow (.var (.inr (0 : Fin 1)))) (emb fuel)) :=
    Derivation.universalElimination (emb fuel) induction
  rw [peelPrefixRowInstantiate] at row
  exact fulfill fuel q r start stop a b ⟨row⟩ cell walk hd tl

#print axioms exact_OpenStatPeelCommonPrefix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixProofV1
