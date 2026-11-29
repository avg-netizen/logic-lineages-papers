module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add congAddLeft leftSuccessor)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc addZero addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1 (exact_OpenPoolLengthNil exact_OpenPoolLengthCons)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1 (exact_OpenFAbsRelativeQueries)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapScopeProofV1
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (exact_StatLambdaWrapRows statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)

attribute [local irreducible] programGraph singletonMatrixValue statLambdaWrap

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem wrapFormula (out binders leaf : OTerm α) :
    statLambdaWrapGraph out binders leaf = programGraph statLambdaWrap out ![binders,leaf] := by
  unfold statLambdaWrapGraph statLambdaWrap ID1Completion.InternalRawListRecursion.recGraph
  congr 1

private theorem retape (M : Program 3) (arg depth depth' raw raw' out out' : OTerm α)
    (atDepth : D B Γ (eqn depth depth')) (atRaw : D B Γ (eqn raw raw'))
    (atOut : D B Γ (eqn out out')) (original : D B Γ (matrixColumnReport true M arg depth raw out)) :
    D B Γ (matrixColumnReport true M arg depth' raw' out') := by
  let P := singletonMatrixValue M
  have moved : D B Γ (programGraph P (suc out) ![arg,depth',raw']) :=
    inputsTransport P (suc out) ![arg,depth,raw] ![arg,depth',raw']
      (fun i => Fin.cases ⟨refl arg⟩ (Fin.cases atDepth (Fin.cases atRaw (fun j => Fin.elim0 j))) i) original
  exact outputTransport P (suc out) (suc out') ![arg,depth',raw'] (atOut.map congSuc) moved

private theorem factsRename {β : Type} (M : Program 3) (binders arg depth raw leaf image mapped count : OTerm α)
    (j : α → β) :
    (statWrapMatrixFacts M binders arg depth raw leaf image mapped count).relabel j =
      statWrapMatrixFacts M (binders.relabel j) (arg.relabel j) (depth.relabel j) (raw.relabel j)
        (leaf.relabel j) (image.relabel j) (mapped.relabel j) (count.relabel j) := by
  change (statLambdaWrapGraph raw binders leaf).relabel j ⊓
    ((statLambdaWrapGraph image binders mapped).relabel j ⊓
      ((unary poolLength count binders).relabel j ⊓
        (matrixColumnReport true M arg (add depth count) leaf mapped).relabel j)) = _
  rw [statLambdaWrapRename,statLambdaWrapRename,unaryRename,matrixColumnReportRename,addRelabel]
  rfl

private theorem runNil (M : Program 3) (arg depth raw leaf image mapped count : OTerm α)
    (seen : D B Γ (statWrapMatrixFacts M z arg depth raw leaf image mapped count)) :
    D B Γ (matrixColumnReport true M arg depth raw image) := by
  have original := andL seen
  have imageWrap := andL (andR seen)
  have length := andL (andR (andR seen))
  have leafRun := andR (andR (andR seen))
  have rows := exact_StatLambdaWrapRows B α Γ
  have a := valueUnique statLambdaWrap leaf raw ![z,leaf]
    (by simpa only [wrapFormula] using rows.1 leaf) (by simpa only [wrapFormula] using original)
  have b := valueUnique statLambdaWrap mapped image ![z,mapped]
    (by simpa only [wrapFormula] using rows.1 mapped) (by simpa only [wrapFormula] using imageWrap)
  obtain ⟨countZero⟩ := valueUnique poolLength count z ![z] length (exact_OpenPoolLengthNil B α Γ)
  have d : D B Γ (eqn (add depth count) depth) := ⟨trans (congAddLeft depth countZero) (addZero depth)⟩
  exact retape M arg (add depth count) depth leaf raw mapped image d a b leafRun

private theorem runConsReports (M : Program 3)
    (binders dom tail arg depth raw leaf image mapped count tailCount child childImage : OTerm α)
    (cell : D B Γ (consGraph binders dom tail))
    (prior : D B Γ (statWrapMatrixRow M tail))
    (seen : D B Γ (statWrapMatrixFacts M binders arg depth raw leaf image mapped count))
    (len : D B Γ (unary poolLength tailCount tail))
    (first : D B Γ (statLambdaWrapGraph child tail leaf))
    (second : D B Γ (statLambdaWrapGraph childImage tail mapped)) :
    D B Γ (matrixColumnReport true M arg depth raw image) := by
  have length := andL (andR (andR seen))
  have expectedLength := exact_OpenPoolLengthCons B α Γ binders dom tail tailCount cell len
  obtain ⟨nextLength⟩ := valueUnique poolLength count (suc tailCount) ![binders] length expectedLength
  have depthEq : D B Γ (eqn (add depth count) (add (suc depth) tailCount)) :=
    ⟨trans (congAddLeft depth nextLength) (trans (addSucc depth tailCount) (symm (leftSuccessor depth tailCount)))⟩
  have leafRun : D B Γ (matrixColumnReport true M arg (add (suc depth) tailCount) leaf mapped) :=
    retape M arg (add depth count) (add (suc depth) tailCount) leaf leaf mapped mapped
      depthEq ⟨refl leaf⟩ ⟨refl mapped⟩ (andR (andR (andR seen)))
  obtain ⟨rule⟩ := statWrapMatrixRowUse M tail ![arg,suc depth,child,leaf,childImage,mapped,tailCount] prior
  obtain ⟨hyp⟩ := andI first (andI second (andI len leafRun))
  have inner : D B Γ (matrixColumnReport true M arg (suc depth) child childImage) :=
    ⟨Derivation.implicationElimination rule hyp⟩
  have canonical := exact_MatrixProjectedLambda M arg depth dom child childImage inner
  have rows := (exact_StatLambdaWrapRows B α Γ).2
  have outer := rows binders dom tail leaf child cell first
  have outerImage := rows binders dom tail mapped childImage cell second
  have a := valueUnique statLambdaWrap (rawLambdaTerm dom child) raw ![binders,leaf]
    (by simpa only [wrapFormula] using outer) (by simpa only [wrapFormula] using andL seen)
  have b := valueUnique statLambdaWrap (rawLambdaTerm dom childImage) image ![binders,mapped]
    (by simpa only [wrapFormula] using outerImage) (by simpa only [wrapFormula] using andL (andR seen))
  exact retape M arg depth depth (rawLambdaTerm dom child) raw (rawLambdaTerm dom childImage) image
    ⟨refl depth⟩ a b canonical

set_option maxHeartbeats 350000 in
private theorem runCons (M : Program 3)
    (binders dom tail arg depth raw leaf image mapped count : OTerm α)
    (cell : D B Γ (consGraph binders dom tail))
    (prior : D B Γ (statWrapMatrixRow M tail))
    (seen : D B Γ (statWrapMatrixFacts M binders arg depth raw leaf image mapped count)) :
    D B Γ (matrixColumnReport true M arg depth raw image) := by
  let goal := matrixColumnReport true M arg depth raw image
  apply programCases poolLength ![tail] goal
  intro β j Δ tailCount keep len
  let suffix := tail.relabel j
  let tapes : Fin 2 → Fin 2 → OTerm β := ![![suffix,leaf.relabel j], ![suffix,mapped.relabel j] ]
  have len' : D B Δ (unary poolLength tailCount suffix) := by
    simpa only [suffix,inputsRename,unary] using len
  refine exact_OpenFAbsRelativeQueries 2 2 (fun _ => statLambdaWrap) B β Δ tapes (goal.relabel j) ?_
  intro γ k Θ outs stay traces
  let ren := k ∘ j
  have all (f : Formula α) (mem : f ∈ Γ) : f.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f mem)
  have c : D B Θ (consGraph (binders.relabel ren) (dom.relabel ren) (tail.relabel ren)) := by
    simpa only [consGraphRename] using renameInto cell ren Θ all
  have prev : D B Θ (statWrapMatrixRow M (tail.relabel ren)) := by
    simpa only [statWrapMatrixRowRename] using renameInto prior ren Θ all
  have facts : D B Θ (statWrapMatrixFacts M (binders.relabel ren) (arg.relabel ren) (depth.relabel ren)
      (raw.relabel ren) (leaf.relabel ren) (image.relabel ren) (mapped.relabel ren) (count.relabel ren)) := by
    simpa only [factsRename] using renameInto seen ren Θ all
  have lc : D B Θ (unary poolLength (tailCount.relabel k) (tail.relabel ren)) := by
    simpa only [unaryRename,suffix,ren,Term.relabel_relabel] using renameInto len' k Θ stay
  have trace (slot : Fin 2) (body : OTerm α)
      (atTape : tapes slot = ![suffix,body.relabel j]) :
      D B Θ (statLambdaWrapGraph (outs slot) (tail.relabel ren) (body.relabel ren)) := by
    rw [wrapFormula]
    have live : G B Θ statLambdaWrap (outs slot) (fun i => (tapes slot i).relabel k) := traces slot
    rw [atTape] at live
    simpa only [binaryInputsRename,suffix,ren,Term.relabel_relabel] using live
  have done := runConsReports M (binders.relabel ren) (dom.relabel ren) (tail.relabel ren)
    (arg.relabel ren) (depth.relabel ren) (raw.relabel ren) (leaf.relabel ren) (image.relabel ren)
    (mapped.relabel ren) (count.relabel ren) (tailCount.relabel k) (outs 0) (outs 1)
    c prev facts lc (trace 0 leaf rfl) (trace 1 mapped rfl)
  simpa only [goal,formulaRelabelComposition,matrixColumnReportRename,ren,Term.relabel_relabel] using done

private theorem baseRow (M : Program 3) : D B Γ (statWrapMatrixRow M z) := by
  apply statWrapMatrixRowIntro M z
  intro β j Δ v keep
  rw [zRelabel]
  let h := statWrapMatrixFacts M z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  obtain ⟨done⟩ := runNil M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (show D B (h :: Δ) h from ⟨.hypothesis List.mem_cons_self⟩)
  exact ⟨.implicationIntroduction done⟩

private theorem consRow (M : Program 3) (code head tail : OTerm α) (cell : D B Γ (consGraph code head tail))
    (prior : D B Γ (statWrapMatrixRow M tail)) : D B Γ (statWrapMatrixRow M code) := by
  apply statWrapMatrixRowIntro M code
  intro β j Δ v keep
  let h := statWrapMatrixFacts M (code.relabel j) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  have c : D B (h :: Δ) (consGraph (code.relabel j) (head.relabel j) (tail.relabel j)) := by
    simpa only [consGraphRename] using addOne h (renameInto cell j Δ keep)
  have p : D B (h :: Δ) (statWrapMatrixRow M (tail.relabel j)) := by
    simpa only [statWrapMatrixRowRename] using addOne h (renameInto prior j Δ keep)
  obtain ⟨done⟩ := runCons M (code.relabel j) (head.relabel j) (tail.relabel j)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) c p
    (show D B (h :: Δ) h from ⟨.hypothesis List.mem_cons_self⟩)
  exact ⟨.implicationIntroduction done⟩

private theorem constructorsAt (M : Program 3) : D B Γ (constructors (statWrapInvariant (α:=α) M)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (statWrapInvariant M))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let c := consGraph code head tail
  let p := statWrapMatrixRow M tail
  let Δ := p :: c :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (c.imp ((atIndex (statWrapInvariant M) 2).imp (atIndex (statWrapInvariant M) 0)))
  simp only [statWrapAtIndex]
  obtain ⟨done⟩ := consRow M (B:=B) (Γ:=Δ) code head tail
    ⟨.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩ ⟨.hypothesis List.mem_cons_self⟩
  exact ⟨.implicationIntroduction (.implicationIntroduction done)⟩

theorem exact_OpenStatWrapMatrixForward : OpenStatWrapMatrixForward := by
  intro M B α Γ binders arg depth raw leaf image mapped count active
  have initial : D B Γ (atCode (statWrapInvariant M) z) := by
    rw [statWrapAtCode]
    exact baseRow M
  obtain ⟨start⟩ := initial
  obtain ⟨step⟩ := constructorsAt (B:=B) (Γ:=Γ) M
  have inductionInputs : D B Γ (premises (statWrapInvariant M)) := ⟨.conjunctionIntroduction start step⟩
  have universal := actualOriginalListInductionAtCode B α Γ (statWrapInvariant M) binders inductionInputs
  rw [statWrapAtCode] at universal
  obtain ⟨rule⟩ := statWrapMatrixRowUse M binders ![arg,depth,raw,leaf,image,mapped,count] universal
  obtain ⟨facts⟩ := active
  exact ⟨.implicationElimination rule facts⟩

#print axioms exact_OpenStatWrapMatrixForward

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapRowsProofV1
