module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! The original physical constructor measure rows, compared through a
single actual output of the same bump/combine/join program. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure actualArgsMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2 (physicalMeasure)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem compareKnown (M : Program 1) (a b l r result : OTerm α)
    (left : D B Γ (unary M l a)) (right : D B Γ (unary M r b))
    (builtL : D B Γ (unary M result a)) (builtR : D B Γ (unary M result b)) :
    D B Γ (eqn l r) := by
  obtain ⟨first⟩ := valueUnique M l result ![a] left builtL
  obtain ⟨last⟩ := valueUnique M result r ![b] builtR right
  exact ⟨trans first last⟩

@[expose] def unaryMeasureParent {α : Type} (isLambda : Bool) (header child : OTerm α) : OTerm α :=
  if isLambda then lambdaTerm header child else ordinaryKey header child

private theorem unaryParentRename {β : Type} (lambda : Bool) (h q : OTerm α) (j : α → β) :
    (unaryMeasureParent lambda h q).relabel j = unaryMeasureParent lambda (h.relabel j) (q.relabel j) := by
  cases lambda
  · exact ordinaryRename h q j
  · exact lambdaRename h q j

theorem exact_OpenUnaryConstructorMeasureEquality (F : Program 1) (lambda : Bool)
    (dom dom' a b child l r : OTerm α)
    (leftChild : D B Γ (unary (physicalMeasure F lambda) child a))
    (rightChild : D B Γ (unary (physicalMeasure F lambda) child b))
    (left : D B Γ (unary (actualTermMeasure F) l (unaryMeasureParent lambda dom a)))
    (right : D B Γ (unary (actualTermMeasure F) r (unaryMeasureParent lambda dom' b))) :
    D B Γ (eqn l r) := by
  apply programCases lambdaBump ![child] (eqn l r)
  intro β j Δ result keep bump
  let da := dom.relabel j
  let db := dom'.relabel j
  let x := a.relabel j
  let y := b.relabel j
  let value := child.relabel j
  have a' := exchangeImageFork j Δ keep leftChild
  have b' := exchangeImageFork j Δ keep rightChild
  have l' := exchangeImageFork j Δ keep left
  have r' := exchangeImageFork j Δ keep right
  simp only [exchangeImageUnaryRename,unaryParentRename] at a' b' l' r'
  rw [inputsRename] at bump
  rw [eqnRelabel]
  apply compareKnown (actualTermMeasure F) (unaryMeasureParent lambda da x) (unaryMeasureParent lambda db y)
    (l.relabel j) (r.relabel j) result l' r'
  · cases lambda
    · exact exact_OpenOrdinaryMeasure F B β Δ da x value result a' bump
    · exact exact_OpenLambdaMeasure F B β Δ da x value result a' bump
  · cases lambda
    · exact exact_OpenOrdinaryMeasure F B β Δ db y value result b' bump
    · exact exact_OpenLambdaMeasure F B β Δ db y value result b' bump

@[expose] def binaryMeasureParent {α : Type} (terms : Bool) (dom cod a b : OTerm α) : OTerm α :=
  if terms then auxiliaryTerm dom cod a b else rawCons a b

private theorem binaryParentRename {β : Type} (terms : Bool) (dom cod a b : OTerm α) (j : α → β) :
    (binaryMeasureParent terms dom cod a b).relabel j =
      binaryMeasureParent terms (dom.relabel j) (cod.relabel j) (a.relabel j) (b.relabel j) := by
  cases terms
  · exact rawConsRename a b j
  · exact auxiliaryRename dom cod a b j

theorem exact_OpenBinaryConstructorMeasureEquality (F : Program 1) (terms : Bool)
    (dom dom' cod cod' a a' b b' ma mb l r : OTerm α)
    (la : D B Γ (unary (physicalMeasure F true) ma a))
    (ra : D B Γ (unary (physicalMeasure F true) ma a'))
    (lb : D B Γ (unary (physicalMeasure F terms) mb b))
    (rb : D B Γ (unary (physicalMeasure F terms) mb b'))
    (left : D B Γ (unary (physicalMeasure F terms) l (binaryMeasureParent terms dom cod a b)))
    (right : D B Γ (unary (physicalMeasure F terms) r (binaryMeasureParent terms dom' cod' a' b'))) :
    D B Γ (eqn l r) := by
  apply programCases chosenCombine ![ma,mb] (eqn l r)
  intro β j Δ result keep combined
  let da := dom.relabel j
  let db := dom'.relabel j
  let ca := cod.relabel j
  let cb := cod'.relabel j
  let x := a.relabel j
  let y := a'.relabel j
  let u := b.relabel j
  let v := b'.relabel j
  let m := ma.relabel j
  let n := mb.relabel j
  have x' := exchangeImageFork j Δ keep la
  have y' := exchangeImageFork j Δ keep ra
  have u' := exchangeImageFork j Δ keep lb
  have v' := exchangeImageFork j Δ keep rb
  have l' := exchangeImageFork j Δ keep left
  have r' := exchangeImageFork j Δ keep right
  simp only [exchangeImageUnaryRename,binaryParentRename] at x' y' u' v' l' r'
  rw [binaryInputsRename] at combined
  rw [eqnRelabel]
  apply compareKnown (physicalMeasure F terms) (binaryMeasureParent terms da ca x u)
    (binaryMeasureParent terms db cb y v) (l.relabel j) (r.relabel j) result l' r'
  · cases terms
    · exact exact_OpenArgsConsMeasure F B β Δ x u m n result x' u' combined
    · exact exact_OpenAuxMeasure F B β Δ da ca x u m n result x' u' combined
  · cases terms
    · exact exact_OpenArgsConsMeasure F B β Δ y v m n result y' v' combined
    · exact exact_OpenAuxMeasure F B β Δ db cb y v m n result y' v' combined

theorem exact_OpenNumberedConstructorMeasureEquality (F : Program 1)
    (h h' ty ty' tag tag' a a' b b' ma mb l r : OTerm α)
    (label : D B Γ (eqn tag tag'))
    (la : D B Γ (unary (actualArgsMeasure F) ma a))
    (ra : D B Γ (unary (actualArgsMeasure F) ma a'))
    (lb : D B Γ (unary (actualArgsMeasure F) mb b))
    (rb : D B Γ (unary (actualArgsMeasure F) mb b'))
    (left : D B Γ (unary (actualTermMeasure F) l (numberedTerm h ty tag a b)))
    (right : D B Γ (unary (actualTermMeasure F) r (numberedTerm h' ty' tag' a' b'))) :
    D B Γ (eqn l r) := by
  apply programCases numberedJoin ![tag,ma,mb] (eqn l r)
  intro β j Δ result keep joined
  let p := tag.relabel j
  let q := tag'.relabel j
  let m := ma.relabel j
  let n := mb.relabel j
  let x := a.relabel j
  let y := a'.relabel j
  let u := b.relabel j
  let v := b'.relabel j
  have same := exchangeImageFork j Δ keep label
  have x' := exchangeImageFork j Δ keep la
  have y' := exchangeImageFork j Δ keep ra
  have u' := exchangeImageFork j Δ keep lb
  have v' := exchangeImageFork j Δ keep rb
  have l' := exchangeImageFork j Δ keep left
  have r' := exchangeImageFork j Δ keep right
  simp only [exchangeImageUnaryRename,numberedRename] at x' y' u' v' l' r'
  rw [eqnRelabel] at same ⊢
  rw [tripleInputsRename] at joined
  have moved := inputsTransport numberedJoin result ![p,m,n] ![q,m,n]
    (fun i => Fin.cases same (Fin.cases ⟨refl m⟩ (Fin.cases ⟨refl n⟩ (fun k => Fin.elim0 k))) i) joined
  exact compareKnown (actualTermMeasure F) _ _ (l.relabel j) (r.relabel j) result l' r'
    (exact_OpenNumberedMeasure F B β Δ (h.relabel j) (ty.relabel j) p x u m n result x' u' joined)
    (exact_OpenNumberedMeasure F B β Δ (h'.relabel j) (ty'.relabel j) q y v m n result y' v' moved)

#print axioms exact_OpenUnaryConstructorMeasureEquality
#print axioms exact_OpenBinaryConstructorMeasureEquality
#print axioms exact_OpenNumberedConstructorMeasureEquality

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2
