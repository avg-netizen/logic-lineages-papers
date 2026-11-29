module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Both physical argument-list measures agree on each original positive
argument exchange, through the smaller changed head or tail. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureArgsStepProofV1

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
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1 (exact_OpenExchangeArgumentsRejectZero)

open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds exact_OpenSparsePairStrict)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1 (exact_OpenExchangeConsParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2 (exact_OpenBinaryConstructorMeasureEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (exchangePairRankRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withChildren (P : ExchangeImagePrograms) (F : Program 1)
    (a b t u l r lh rh lt rt : OTerm α)
    (before : D B Γ (exchangeMeasureBelow P F (pairTerm (rawCons a t) (rawCons b u))))
    (sa : D B Γ (unary (imageSyntax P true) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P true) (suc z) b))
    (st : D B Γ (unary (imageSyntax P false) (suc z) t))
    (su : D B Γ (unary (imageSyntax P false) (suc z) u))
    (edge : G B Γ (imageExchange P false) (suc z) ![rawCons a t,rawCons b u])
    (ml : D B Γ (unary (physicalMeasure F false) l (rawCons a t)))
    (mr : D B Γ (unary (physicalMeasure F false) r (rawCons b u)))
    (hm : D B Γ (unary (physicalMeasure F true) lh a))
    (hn : D B Γ (unary (physicalMeasure F true) rh b))
    (tm : D B Γ (unary (physicalMeasure F false) lt t))
    (tn : D B Γ (unary (physicalMeasure F false) rt u)) :
    D B Γ (eqn l r) := by
  let key := pairTerm (rawCons a t) (rawCons b u)
  let H := programGraph (imageExchange P true) (suc z) ![a,b] ⊓ eqn t u
  let T := eqn a b ⊓ programGraph (imageExchange P false) (suc z) ![t,u]
  obtain ⟨aSmall,tSmall⟩ := exact_OpenRawConsBounds B α Γ a t
  obtain ⟨bSmall,uSmall⟩ := exact_OpenRawConsBounds B α Γ b u
  have lowH := exact_OpenSparsePairStrict B α Γ a b (rawCons a t) (rawCons b u) aSmall bSmall
  have lowT := exact_OpenSparsePairStrict B α Γ t u (rawCons a t) (rawCons b u) tSmall uSmall
  have build (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ)
      (equalHead : D B Δ (eqn lh rh)) (equalTail : D B Δ (eqn lt rt)) : D B Δ (eqn l r) := by
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    exact exact_OpenBinaryConstructorMeasureEquality F false z z z z a b t u lh lt l r
      (m hm) (exact_AlignPhysicalMeasure F true b lh rh equalHead (m hn))
      (m tm) (exact_AlignPhysicalMeasure F false u lt rt equalTail (m tn)) (m ml) (m mr)
  have fromHead : D B (H :: Γ) (eqn l r) := by
    let Δ := H :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have h : Derivation B Δ H := .hypothesis List.mem_cons_self
    apply build Δ keep
    · exact exact_PreviousStructuralMeasure P F true key a b lh rh
        (m lowH) (m before) (m sa) (m sb) ⟨.conjunctionLeft h⟩ (m hm) (m hn)
    · exact exact_EqualPhysicalMeasure F false t u lt rt ⟨.conjunctionRight h⟩ (m tm) (m tn)
  have fromTail : D B (T :: Γ) (eqn l r) := by
    let Δ := T :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have h : Derivation B Δ T := .hypothesis List.mem_cons_self
    apply build Δ keep
    · exact exact_EqualPhysicalMeasure F true a b lh rh ⟨.conjunctionLeft h⟩ (m hm) (m hn)
    · exact exact_PreviousStructuralMeasure P F false key t u lt rt
        (m lowT) (m before) (m st) (m su) ⟨.conjunctionRight h⟩ (m tm) (m tn)
  obtain ⟨parts⟩ := (exact_OpenExchangeConsParts P.head P.declaration rawExchangeBag B α Γ a b t u).mp edge
  obtain ⟨h⟩ := fromHead
  obtain ⟨t⟩ := fromTail
  exact ⟨disjunctionElimination parts (.implicationIntroduction h) (.implicationIntroduction t)⟩

private theorem packedStep (P : ExchangeImagePrograms) (F : Program 1)
    (a b t u l r : OTerm α)
    (before : D B Γ (exchangeMeasureBelow P F (pairTerm (rawCons a t) (rawCons b u))))
    (sa : D B Γ (unary (imageSyntax P true) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P true) (suc z) b))
    (st : D B Γ (unary (imageSyntax P false) (suc z) t))
    (su : D B Γ (unary (imageSyntax P false) (suc z) u))
    (edge : G B Γ (imageExchange P false) (suc z) ![rawCons a t,rawCons b u])
    (ml : D B Γ (unary (physicalMeasure F false) l (rawCons a t)))
    (mr : D B Γ (unary (physicalMeasure F false) r (rawCons b u))) :
    D B Γ (eqn l r) := by
  let goal := eqn l r
  apply exact_PhysicalMeasurePair F true a b goal
  intro β j Δ lh rh keep hm hn
  apply exact_PhysicalMeasurePair F false (t.relabel j) (u.relabel j) (goal.relabel j)
  intro γ k Θ lt rt stay tm tn
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have liftHM := exchangeImageFork k Θ stay hm
  have liftHN := exchangeImageFork k Θ stay hn
  simp only [exchangeImageUnaryRename,Term.relabel_relabel] at liftHM liftHN
  have lifted := exchangeImageFork m Θ all before
  simp only [exchangeMeasureBelowRename,exchangePairRankRename,rawConsRename] at lifted
  have dl := exchangeImageFork m Θ all sa
  have dr := exchangeImageFork m Θ all sb
  have dt := exchangeImageFork m Θ all st
  have du := exchangeImageFork m Θ all su
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at dl dr dt du
  have old := exchangeImageFork m Θ all edge
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel,rawConsRename] at old
  have seenL := exchangeImageFork m Θ all ml
  have seenR := exchangeImageFork m Θ all mr
  simp only [exchangeImageUnaryRename,rawConsRename] at seenL seenR
  have tm' : D B Θ (unary (physicalMeasure F false) lt (t.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using tm
  have tn' : D B Θ (unary (physicalMeasure F false) rt (u.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using tn
  simp only [formulaRelabelComposition,goal,eqnRelabel]
  simpa only [m,Term.relabel_relabel] using
    (withChildren P F (a.relabel m) (b.relabel m) (t.relabel m) (u.relabel m)
      (l.relabel m) (r.relabel m) (lh.relabel k) (rh.relabel k) lt rt
      lifted dl dr dt du old seenL seenR liftHM liftHN tm' tn')

theorem exact_ExchangeArgumentMeasureStep (P : ExchangeImagePrograms) (F : Program 1)
    (a b l r : OTerm α)
    (before : D B Γ (exchangeMeasureBelow P F (pairTerm a b)))
    (sa : D B Γ (unary (imageSyntax P false) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P false) (suc z) b))
    (edge : G B Γ (imageExchange P false) (suc z) ![a,b])
    (ml : D B Γ (unary (physicalMeasure F false) l a))
    (mr : D B Γ (unary (physicalMeasure F false) r b)) :
    D B Γ (eqn l r) := by
  let goal := eqn l r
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
  simp only [exchangeMeasureBelowRename, exchangePairRankRename] at past
  have prior := exchangeMeasureMoveBelow P F (pairTerm u v) (pairTerm a' b') (exchangeImagePairEqual u v a' b' eqA eqB) past
  have old := exchangeImageFork m Θ all edge
  simp only [exchangeImageGraphRename, sucRelabel, zRelabel] at old
  have leftRun := exchangeImageFork m Θ all ml
  have rightRun := exchangeImageFork m Θ all mr
  simp only [exchangeImageUnaryRename] at leftRun rightRun
  simp only [formulaRelabelComposition, goal, eqnRelabel,Term.relabel_relabel]
  exact packedStep P F (ah.relabel k) bh (atail.relabel k) btail (l.relabel m) (r.relabel m) prior
    leftH ⟨Derivation.conjunctionLeft rightBoth⟩ leftT ⟨Derivation.conjunctionRight rightBoth⟩
    (exchangeImagePairTape (imageExchange P false) u v a' b' (suc z) eqA eqB old)
    (exchangeImageUnaryTape (physicalMeasure F false) u a' (l.relabel m) eqA leftRun)
    (exchangeImageUnaryTape (physicalMeasure F false) v b' (r.relabel m) eqB rightRun)

#print axioms exact_ExchangeArgumentMeasureStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureArgsStepProofV1
