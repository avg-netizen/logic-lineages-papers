module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof

/-! The original argument column of the simultaneous raw image induction. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageArgumentsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc sucRelabel z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
  (exchangeImageBelowRename exchangeImageMoveBelow exact_PreviousExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1 (exact_ExchangeChooseMatrixPair)
open Paper16AccessibilityMilestoneStructuralStackExchangeConsImageProofV2 (exact_OpenExchangeConsImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1 (exact_OpenExchangeArgumentsRejectZero)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rankRename {β : Type} (a b : OTerm α) (j : α → β) :
    (pairTerm a b).relabel j = pairTerm (a.relabel j) (b.relabel j) := by
  unfold pairTerm
  simp only [ID1Completion.InternalOriginalOrderSyntaxProof.addRelabel,
    ID1Completion.InternalBetaDivisionSyntaxProof.mulRelabel]

private theorem packedStep (P : ExchangeImagePrograms)
    (a b t u input depth l r : OTerm α)
    (before : D B Γ (exchangeImageBelow P (pairTerm (rawCons a t) (rawCons b u))))
    (sa : D B Γ (unary (imageSyntax P true) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P true) (suc z) b))
    (st : D B Γ (unary (imageSyntax P false) (suc z) t))
    (su : D B Γ (unary (imageSyntax P false) (suc z) u))
    (edge : G B Γ (imageExchange P false) (suc z) ![rawCons a t,rawCons b u])
    (ml : D B Γ (matrixColumnReport false P.bound input depth (rawCons a t) l))
    (mr : D B Γ (matrixColumnReport false P.bound input depth (rawCons b u) r)) :
    D B Γ (rawExchangeImage (imageExchange P false) l r) := by
  let goal := rawExchangeImage (imageExchange P false) l r
  apply exact_ExchangeChooseMatrixPair true P.bound input depth a b goal
  intro β j Δ leftHead rightHead keep headL headR
  apply exact_ExchangeChooseMatrixPair false P.bound (input.relabel j) (depth.relabel j)
    (t.relabel j) (u.relabel j) (goal.relabel j)
  intro γ k Θ leftTail rightTail stay tailL tailR
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  let al := a.relabel m
  let br := b.relabel m
  let tl := t.relabel m
  let ur := u.relabel m
  let i := input.relabel m
  let d := depth.relabel m
  have liftHeadL := exchangeImageFork k Θ stay headL
  have liftHeadR := exchangeImageFork k Θ stay headR
  simp only [matrixColumnReportRename, Term.relabel_relabel] at liftHeadL liftHeadR
  have lifted := exchangeImageFork m Θ all before
  simp only [exchangeImageBelowRename, rankRename, rawConsRename] at lifted
  have dl := exchangeImageFork m Θ all sa
  have dr := exchangeImageFork m Θ all sb
  have dt := exchangeImageFork m Θ all st
  have du := exchangeImageFork m Θ all su
  simp only [exchangeImageUnaryRename, sucRelabel, zRelabel] at dl dr dt du
  have old := exchangeImageFork m Θ all edge
  simp only [exchangeImageGraphRename, sucRelabel, zRelabel, rawConsRename] at old
  have tailL' : D B Θ (matrixColumnReport false P.bound i d tl leftTail) := by
    simpa only [i,d,tl,m,Term.relabel_relabel] using tailL
  have tailR' : D B Θ (matrixColumnReport false P.bound i d ur rightTail) := by
    simpa only [i,d,ur,m,Term.relabel_relabel] using tailR
  obtain ⟨lRun,rRun,mapped⟩ := exact_OpenExchangeConsImage P.head P.declaration rawExchangeBag P.bound
    B γ Θ i d al br tl ur (leftHead.relabel k) (rightHead.relabel k) leftTail rightTail
    old liftHeadL liftHeadR tailL' tailR' (fun terms Ξ retain lower selected leftRun rightRun => by
      have past := exchangeImageKeep Ξ retain lifted
      cases terms
      · exact exact_PreviousExchangeImage P false _ tl ur i d leftTail rightTail lower past
          (exchangeImageKeep Ξ retain dt) (exchangeImageKeep Ξ retain du) selected leftRun rightRun
      · exact exact_PreviousExchangeImage P true _ al br i d (leftHead.relabel k) (rightHead.relabel k) lower past
          (exchangeImageKeep Ξ retain dl) (exchangeImageKeep Ξ retain dr) selected leftRun rightRun)
  have seenL := exchangeImageFork m Θ all ml
  have seenR := exchangeImageFork m Θ all mr
  simp only [matrixColumnReportRename, rawConsRename] at seenL seenR
  simp only [formulaRelabelComposition, goal, exchangeImageResultRename,Term.relabel_relabel]
  exact exact_ExchangeImageResult (imageExchange P false) false P.bound i d (rawCons al tl) (rawCons br ur)
    _ _ (l.relabel m) (r.relabel m) lRun rRun seenL seenR mapped

theorem exact_ExchangeArgumentImageStep (P : ExchangeImagePrograms)
    (a b input depth l r : OTerm α)
    (before : D B Γ (exchangeImageBelow P (pairTerm a b)))
    (sa : D B Γ (unary (imageSyntax P false) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P false) (suc z) b))
    (edge : G B Γ (imageExchange P false) (suc z) ![a,b])
    (ml : D B Γ (matrixColumnReport false P.bound input depth a l))
    (mr : D B Γ (matrixColumnReport false P.bound input depth b r)) :
    D B Γ (rawExchangeImage (imageExchange P false) l r) := by
  let goal := rawExchangeImage (imageExchange P false) l r
  have abort (first : Bool) (Δ : List (Formula α)) (retain : ∀ p ∈ Γ, p ∈ Δ)
      (empty : D B Δ (eqn (if first then a else b) z)) : D B Δ goal :=
    (exact_OpenExchangeArgumentsRejectZero P.head P.declaration rawExchangeBag first B α Δ a b
      empty (exchangeImageKeep Δ retain edge)).map Derivation.explosion
  apply exact_GuardArgumentCases P.annotation P.type P.headSyntax (constantOne 1) B α Γ a goal sa
  · exact abort true _ (fun _ h => List.mem_cons_of_mem _ h) ⟨.hypothesis List.mem_cons_self⟩
  intro β j Δ ah atail keep shapeA reportA
  have right := exchangeImageFork j Δ keep sb
  simp only [exchangeImageUnaryRename, sucRelabel, zRelabel] at right
  apply exact_GuardArgumentCases P.annotation P.type P.headSyntax (constantOne 1) B β Δ
    (b.relabel j) (goal.relabel j) right
  · let Ξ := eqn (b.relabel j) z :: Δ
    have keep' (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ Ξ :=
      List.mem_cons_of_mem _ (keep p hp)
    have actual := exchangeImageFork j Ξ keep' edge
    simp only [exchangeImageGraphRename, sucRelabel, zRelabel] at actual
    exact (exact_OpenExchangeArgumentsRejectZero P.head P.declaration rawExchangeBag false B β Ξ
      (a.relabel j) (b.relabel j) ⟨.hypothesis List.mem_cons_self⟩ actual).map Derivation.explosion
  intro γ k Θ bh btail stay shapeB reportB
  let m := k ∘ j
  let u := a.relabel m
  let v := b.relabel m
  let a' := rawCons (ah.relabel k) (atail.relabel k)
  let b' := rawCons bh btail
  let i := input.relabel m
  let d := depth.relabel m
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have eqA : D B Θ (eqn u a') := by
    simpa only [u,a',m,eqnRelabel,rawConsRename,Term.relabel_relabel] using exchangeImageFork k Θ stay shapeA
  have eqB : D B Θ (eqn v b') := by
    simpa only [v,b',m,Term.relabel_relabel] using shapeB
  obtain ⟨leftBoth⟩ := reportA
  obtain ⟨rightBoth⟩ := reportB
  have leftH := exchangeImageFork k Θ stay (⟨Derivation.conjunctionLeft leftBoth⟩ :
    D B Δ (unary (imageSyntax P true) (suc z) ah))
  have leftT := exchangeImageFork k Θ stay (⟨Derivation.conjunctionRight leftBoth⟩ :
    D B Δ (unary (imageSyntax P false) (suc z) atail))
  simp only [exchangeImageUnaryRename, sucRelabel, zRelabel] at leftH leftT
  have past := exchangeImageFork m Θ all before
  simp only [exchangeImageBelowRename, rankRename] at past
  have prior := exchangeImageMoveBelow P (pairTerm u v) (pairTerm a' b') (exchangeImagePairEqual u v a' b' eqA eqB) past
  have old := exchangeImageFork m Θ all edge
  simp only [exchangeImageGraphRename, sucRelabel, zRelabel] at old
  have leftRun := exchangeImageFork m Θ all ml
  have rightRun := exchangeImageFork m Θ all mr
  simp only [matrixColumnReportRename] at leftRun rightRun
  simp only [formulaRelabelComposition, goal, exchangeImageResultRename,Term.relabel_relabel]
  exact packedStep P (ah.relabel k) bh (atail.relabel k) btail i d (l.relabel m) (r.relabel m) prior
    leftH ⟨Derivation.conjunctionLeft rightBoth⟩ leftT ⟨Derivation.conjunctionRight rightBoth⟩
    (exchangeImagePairTape (imageExchange P false) u v a' b' (suc z) eqA eqB old)
    (exchangeImageColumnTape false P.bound i d u a' (l.relabel m) eqA leftRun)
    (exchangeImageColumnTape false P.bound i d v b' (r.relabel m) eqB rightRun)

#print axioms exact_ExchangeArgumentImageStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageArgumentsProofV1
