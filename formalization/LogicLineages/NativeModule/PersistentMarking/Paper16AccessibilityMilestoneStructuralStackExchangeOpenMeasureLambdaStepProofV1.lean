module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Literal lambda measure equality along the smaller body exchange. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureLambdaStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardLambda)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename)

open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2 (exact_OpenUnaryConstructorMeasureEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2 (exact_PreviousStructuralMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open SourceComputabilityFormulaSupportProof (numeral)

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


theorem exact_ExchangeLambdaMeasureStep (P : ExchangeImagePrograms) (F : Program 1)
    (dom dom' q r l out : OTerm α)
    (src : TermMeasureFrame P F B Γ (lambdaTerm dom q) (lambdaTerm dom' r) l out) :
    D B Γ (eqn l out) := by
  let goal := eqn l out
  apply exact_PhysicalMeasurePair F true q r goal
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
  let a := lambdaTerm d f
  let b := lambdaTerm d' g
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have here := termMeasureFrameRename m Θ all src
  simp only [lambdaRename] at here
  have aa : G B Θ P.annotation c ![f] := by simpa only [f,m,q',Term.relabel_relabel] using aq
  have ab : G B Θ P.annotation e ![g] := by simpa only [g,m,r',Term.relabel_relabel] using ar
  obtain ⟨sl⟩ := (exact_GuardLambda P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ d f c aa).mp here.leftSyntax
  obtain ⟨sr⟩ := (exact_GuardLambda P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ d' g e ab).mp here.rightSyntax
  obtain ⟨parts⟩ := (exact_OpenExchangeTermParts P.head P.declaration rawExchangeBag
    2 2 B γ Θ [d,f] [d',g] (by decide) rfl rfl).mp here.source
  have lower := exact_OpenSparsePairStrict B γ Θ f g a b
    (exact_PackedRawFieldBound B γ Θ (numeral 2) [d,f] f (by simp))
    (exact_PackedRawFieldBound B γ Θ (numeral 2) [d',g] g (by simp))
  have lx := exchangeImageFork k Θ stay mx
  have ry := exchangeImageFork k Θ stay my
  simp only [exchangeImageUnaryRename,Term.relabel_relabel] at lx ry
  have same := exact_PreviousStructuralMeasure P F true (pairTerm a b) f g (x.relabel k) (y.relabel k)
    lower here.earlier ⟨.conjunctionRight (.conjunctionRight sl)⟩ ⟨.conjunctionRight (.conjunctionRight sr)⟩
    ⟨.conjunctionRight parts⟩ lx ry
  have shared := exact_AlignPhysicalMeasure F true g (x.relabel k) (y.relabel k) same ry
  simp only [formulaRelabelComposition,goal,eqnRelabel]
  simpa only [m,Term.relabel_relabel] using
    (exact_OpenUnaryConstructorMeasureEquality F true d d' f g (x.relabel k) (l.relabel m) (out.relabel m)
      lx shared here.leftMeasure here.rightMeasure)

#print axioms exact_ExchangeLambdaMeasureStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureLambdaStepProofV1
