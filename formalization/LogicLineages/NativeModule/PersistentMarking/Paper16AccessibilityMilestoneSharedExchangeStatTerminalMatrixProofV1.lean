module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalLiteralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1 (exact_OpenMatrixMarkImages)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeStatTerminalLiteralProofV1 (exact_StatTerminalLiteralIntro)
open Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1 (exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

attribute [local irreducible] programGraph singletonMatrixValue
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem labelRename (f t k bs es : OTerm α) (j : α → β) :
    (labelOutput f t k bs es).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) :=
  numberedRename f t k bs es j

private theorem terminalRename (Decl : Program 1) (q r : OTerm α) (j : α → β) :
    (statTerminalPair Decl q r).relabel j = statTerminalPair Decl (q.relabel j) (r.relabel j) := by
  change (Accepted (statAtomicOrdinary Decl) q r).relabel j ⊔
    (Accepted statAtomicNumbered q r).relabel j = _
  simp only [statTerminalPair,Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]

private theorem moveTerminal (Decl : Program 1) (a b x y : OTerm α)
    (left : D B Γ (eqn a x)) (right : D B Γ (eqn b y))
    (seen : D B Γ (statTerminalPair Decl a b)) : D B Γ (statTerminalPair Decl x y) := by
  have move (P : Program 2) : D B (Accepted P a b :: Γ) (Accepted P x y) := by
    let F := Accepted P a b
    exact inputsTransport P (suc z) ![a,b] ![x,y]
      (fun i => Fin.cases (left.map (fun e => addHyp e F)) (Fin.cases (right.map (fun e => addHyp e F))
        (fun k => Fin.elim0 k)) i) ⟨.hypothesis List.mem_cons_self⟩
  exact exact_ExchangeDisjunctionMap B α Γ _ _ _ _ (move (statAtomicOrdinary Decl)) (move statAtomicNumbered) seen

private theorem columnOutput (M : Program 3) (arg depth raw expected actual : OTerm α)
    (a : D B Γ (matrixColumnReport true M arg depth raw expected))
    (b : D B Γ (matrixColumnReport true M arg depth raw actual)) :
    D B Γ (eqn expected actual) :=
  (valueUnique (singletonMatrixValue M) (suc expected) (suc actual) ![arg,depth,raw] a b).map cancelSuc

private theorem imageMark (Decl : Program 1) (M : Program 3)
    (arg depth head stored stamp base left right : OTerm α)
    (declared : D B Γ (unary Decl stored head))
    (a : D B Γ (matrixColumnReport true M arg depth (markInput head base) left))
    (b : D B Γ (matrixColumnReport true M arg depth (labelOutput head stored stamp base z) right)) :
    D B Γ (statTerminalPair Decl left right) := by
  refine exact_OpenMatrixMarkImages M B α Γ arg depth head stored stamp base left right
    (statTerminalPair Decl left right) a b ?_
  intro β j Δ mapped keep _ q r
  simp only [terminalRename]
  let f := head.relabel j
  let t := stored.relabel j
  let k := stamp.relabel j
  have decl : D B Δ (unary Decl t f) := by
    simpa only [unaryRename,t,f] using renameInto declared j Δ keep
  exact moveTerminal Decl (markInput f mapped) (labelOutput f t k mapped z)
    (left.relabel j) (right.relabel j) (q.map symm) (r.map symm)
    ((exact_StatTerminalLiteralIntro Decl B β Δ f t k k mapped z).1 decl)

set_option maxHeartbeats 380000 in
private theorem imageLower (Decl : Program 1) (M : Program 3)
    (arg depth head stored low high base extras left right : OTerm α)
    (range : D B Γ (ltF low high))
    (a : D B Γ (matrixColumnReport true M arg depth (labelOutput head stored high base extras) left))
    (b : D B Γ (matrixColumnReport true M arg depth (labelOutput head stored low base extras) right)) :
    D B Γ (statTerminalPair Decl left right) := by
  let goal := statTerminalPair Decl left right
  apply exact_MatrixColumnReports false M B α Γ arg depth base goal
  intro β j Δ mappedBase keep list
  apply exact_MatrixColumnReports false M B β Δ (arg.relabel j) (depth.relabel j) (extras.relabel j) (goal.relabel j)
  intro γ k Θ mappedExtras stay extra
  let ren := k ∘ j
  have all (p : Formula α) (mem : p ∈ Γ) : p.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p mem)
  let inp := arg.relabel ren
  let dep := depth.relabel ren
  let f := head.relabel ren
  let t := stored.relabel ren
  let lo := low.relabel ren
  let hi := high.relabel ren
  let bs := base.relabel ren
  let es := extras.relabel ren
  let l := left.relabel ren
  let r := right.relabel ren
  let bs' := mappedBase.relabel k
  let es' := mappedExtras
  let src := labelOutput f t hi bs es
  let dst := labelOutput f t lo bs es
  let leftShape := labelOutput f t hi bs' es'
  let rightShape := labelOutput f t lo bs' es'
  have realBase : D B Θ (matrixColumnReport false M inp dep bs bs') := by
    simpa only [matrixColumnReportRename,inp,dep,bs,bs',ren,Term.relabel_relabel]
      using renameInto list k Θ stay
  have realExtra : D B Θ (matrixColumnReport false M inp dep es es') := by
    simpa only [inp,dep,es,es',ren,Term.relabel_relabel] using extra
  have leftActual : D B Θ (matrixColumnReport true M inp dep src l) := by
    simpa only [matrixColumnReportRename,labelRename,inp,dep,src,f,t,hi,bs,es,l] using renameInto a ren Θ all
  have rightActual : D B Θ (matrixColumnReport true M inp dep dst r) := by
    simpa only [matrixColumnReportRename,labelRename,inp,dep,dst,f,t,lo,bs,es,r] using renameInto b ren Θ all
  have leftBuilt : D B Θ (matrixColumnReport true M inp dep src leftShape) :=
    exact_MatrixProjectedNumbered M B γ Θ inp dep f t hi bs es bs' es' realBase realExtra
  have rightBuilt : D B Θ (matrixColumnReport true M inp dep dst rightShape) :=
    exact_MatrixProjectedNumbered M B γ Θ inp dep f t lo bs es bs' es' realBase realExtra
  have less : D B Θ (ltF lo hi) := by
    simpa only [orderRename,lo,hi] using renameInto range ren Θ all
  have good := (exact_StatTerminalLiteralIntro Decl B γ Θ f t lo hi bs' es').2 less
  have done := moveTerminal Decl leftShape rightShape l r
    (columnOutput M inp dep src leftShape l leftBuilt leftActual)
    (columnOutput M inp dep dst rightShape r rightBuilt rightActual) good
  simpa only [goal,formulaRelabelComposition,terminalRename,ren,l,r,Term.relabel_relabel] using done

set_option maxHeartbeats 330000 in
theorem exact_OpenStatTerminalMatrix : OpenStatTerminalMatrix := by
  intro Decl M B α Γ arg depth source target left right terminal first second
  let goal := statTerminalPair Decl left right
  refine exact_OpenStatTerminalAtoms Decl B α Γ source target goal terminal ?_ ?_
  · intro β j Δ head stored stamp base keep src dst declared
    let i := arg.relabel j
    let d := depth.relabel j
    let l := left.relabel j
    let r := right.relabel j
    have a := renameInto first j Δ keep
    have b := renameInto second j Δ keep
    simp only [matrixColumnReportRename] at a b
    have p := exchangeImageColumnTape true M i d (source.relabel j) (markInput head base) l src a
    have q := exchangeImageColumnTape true M i d (target.relabel j) (labelOutput head stored stamp base z) r dst b
    simpa only [goal,terminalRename] using imageMark Decl M i d head stored stamp base l r declared p q
  · intro β j Δ head stored lo hi base extras keep src dst decreases
    let i := arg.relabel j
    let d := depth.relabel j
    let l := left.relabel j
    let r := right.relabel j
    have a := renameInto first j Δ keep
    have b := renameInto second j Δ keep
    simp only [matrixColumnReportRename] at a b
    have p := exchangeImageColumnTape true M i d (source.relabel j) (labelOutput head stored hi base extras) l src a
    have q := exchangeImageColumnTape true M i d (target.relabel j) (labelOutput head stored lo base extras) r dst b
    simpa only [goal,terminalRename] using imageLower Decl M i d head stored lo hi base extras l r decreases p q

#print axioms exact_OpenStatTerminalMatrix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixProofV1
