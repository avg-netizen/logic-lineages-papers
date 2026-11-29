module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 `66fddf2c153c15166ff899dacafd5d6ed6957082aaa13264c1c4b27b9c5fc2e7`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue successorValue compositionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverLambdaMeasureRowTargets (lambdaBump)
open NumberedWindowInternalCoverNumberedMeasureCombineTargets (numberedJoin)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport packedBody packedBodyRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (typeAtChild listAtChild annotationBase)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1 (rawConstructorArity)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1 (exact_RawConstructorRoute)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1 (exact_OpenRawRankBuild)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def arms : Fin 7 → Program 4 := ![
  namedMeasureRow,
  namedMeasureRow,
  unaryAfter lambdaBump (typeAtChild (measureField 1)),
  literal 4 (Encodable.encode ((1,0) : Nat × Nat)),
  unaryAfter lambdaBump (listAtChild (measureField 1)),
  .composition numberedJoin ![measureField 2,listAtChild (measureField 3),listAtChild (measureField 4)],
  binaryAfter chosenCombine (typeAtChild (measureField 2)) (typeAtChild (measureField 3))]

private theorem rankKey (p old : OTerm α) :
    D B Γ (programGraph currentKey (suc p) ![p,old,z,z]) :=
  unaryGraph .succ (.projection 0) (suc p) p ![p,old,z,z] (successorValue ![p])
    (projectionValue 0 ![p,old,z,z])

private theorem atLiteral (F : Program 1) (tag : Fin 7) (fields : List (OTerm α))
    (out : OTerm α) (arity : fields.length = rawConstructorArity tag)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      let fs := fields.map (fun t => t.relabel j)
      let p := pairTerm (numeral tag.val) (packedBody fs)
      D B Δ (programGraph (scratchTable annotationBase (measureStage F)) old ![p,z,z]) →
      D B Δ (programGraph (arms tag) (out.relabel j) ![p,old,z,z])) :
    D B Γ (unary (actualTermMeasure F) out (rawCons (numeral tag.val) (packedBody fields))) := by
  let prior := pairTerm (numeral tag.val) (packedBody fields)
  apply exact_OpenRawRankBuild annotationBase (measureTermStage F) measureArgsStage true B α Γ prior out
  intro β j Δ old keep table
  simp only [prior,typedPairRename,numeralRename,packedBodyRename] at table ⊢
  let fs := fields.map (fun t => t.relabel j)
  let p := pairTerm (numeral tag.val) (packedBody fs)
  have arity' : fs.length = rawConstructorArity tag := by simp only [fs,List.length_map,arity]
  exact (exact_RawConstructorRoute (unaryAfter F currentKey) arms tag B β Δ p old
    (out.relabel j) fs arity' (rankKey p old)).mpr (step β j Δ old keep table)

private theorem fieldRead (tag slot : Nat) (fields : List (OTerm α)) (value old : OTerm α)
    (held : D B Γ (unary (field slot) value (rawCons (numeral tag) (packedBody fields)))) :
    let p := pairTerm (numeral tag) (packedBody fields)
    D B Γ (programGraph (measureField slot) value ![p,old,z,z]) := by
  intro p
  exact unaryGraph (field slot) currentKey value (rawCons (numeral tag) (packedBody fields))
    ![p,old,z,z] held (rankKey p old)

private theorem termAtOld (F : Program 1) (child : Program 4) (p old value code : OTerm α)
    (table : D B Γ (programGraph (scratchTable annotationBase (measureStage F)) old ![p,z,z]))
    (smaller : D B Γ (ltF value (suc p)))
    (read : D B Γ (programGraph child value ![p,old,z,z]))
    (measured : D B Γ (unary (actualTermMeasure F) code value)) :
    D B Γ (programGraph (typeAtChild child) code ![p,old,z,z]) :=
  (exact_RawRankColumnLookup annotationBase (measureStage F) child cellHead
    B α Γ p old value code table smaller read).mpr measured

private theorem argsAtOld (F : Program 1) (child : Program 4) (p old value code : OTerm α)
    (table : D B Γ (programGraph (scratchTable annotationBase (measureStage F)) old ![p,z,z]))
    (smaller : D B Γ (ltF value (suc p)))
    (read : D B Γ (programGraph child value ![p,old,z,z]))
    (measured : D B Γ (unary (actualArgsMeasure F) code value)) :
    D B Γ (programGraph (listAtChild child) code ![p,old,z,z]) :=
  (exact_RawRankColumnLookup annotationBase (measureStage F) child cellTail
    B α Γ p old value code table smaller read).mpr measured

theorem exact_OpenOrdinaryMeasure : OpenOrdinaryMeasure := by
  intro F B α Γ head args m out measured bump
  apply atLiteral F 4 [head,args] out rfl
  intro β j Δ old keep fields p table
  let h := head.relabel j
  let a := args.relabel j
  let fs := [h,a]
  let raw := rawCons (numeral 4) (packedBody fs)
  have reads := (packedNode (body := B) (Γ := Δ) (literal 1 4) (numeral 4) fs
    (literalGraph 4 ![raw])).2
  have argRead := fieldRead 4 1 fs a old reads.2.1
  have bound := exact_PackedRawFieldBound B β Δ (numeral 4) fs a (by simp [fs])
  have child := argsAtOld F (measureField 1) p old a (m.relabel j) table bound argRead
    (moveReport j Δ keep _ m args measured)
  exact unaryGraph lambdaBump (listAtChild (measureField 1)) (out.relabel j) (m.relabel j)
    ![p,old,z,z] (moveReport j Δ keep _ out m bump) child

theorem exact_OpenNumberedMeasure : OpenNumberedMeasure := by
  intro F B α Γ head ty label base extras ml mr out left right join
  apply atLiteral F 5 [head,ty,label,base,extras] out rfl
  intro β j Δ old keep fields p table
  let h := head.relabel j
  let t := ty.relabel j
  let k := label.relabel j
  let b := base.relabel j
  let e := extras.relabel j
  let fs := [h,t,k,b,e]
  let raw := rawCons (numeral 5) (packedBody fs)
  have reads := (packedNode (body := B) (Γ := Δ) (literal 1 5) (numeral 5) fs
    (literalGraph 5 ![raw])).2
  have labelRead := fieldRead 5 2 fs k old reads.2.2.1
  have argL := fieldRead 5 3 fs b old reads.2.2.2.1
  have argR := fieldRead 5 4 fs e old reads.2.2.2.2.1
  have lowL := exact_PackedRawFieldBound B β Δ (numeral 5) fs b (by simp [fs])
  have lowR := exact_PackedRawFieldBound B β Δ (numeral 5) fs e (by simp [fs])
  have ownL := argsAtOld F (measureField 3) p old b (ml.relabel j) table lowL argL
    (moveReport j Δ keep _ ml base left)
  have ownR := argsAtOld F (measureField 4) p old e (mr.relabel j) table lowR argR
    (moveReport j Δ keep _ mr extras right)
  have joined := renameInto join j Δ keep
  simp only [programRename,tripleInputsRename] at joined
  apply compositionValue numberedJoin ![measureField 2,listAtChild (measureField 3),listAtChild (measureField 4)]
    (out.relabel j) ![p,old,z,z] ![k,ml.relabel j,mr.relabel j] joined
  intro i
  exact Fin.cases labelRead (Fin.cases ownL (Fin.cases ownR (fun e => Fin.elim0 e))) i

theorem exact_OpenArgsConsMeasure : OpenArgsConsMeasure := by
  intro F B α Γ head tail mh mt out left right join
  apply exact_OpenRawRankBuild annotationBase (measureTermStage F) measureArgsStage false
    B α Γ (pairTerm head tail) out
  intro β j Δ old keep table
  simp only [typedPairRename] at table ⊢
  let h := head.relabel j
  let t := tail.relabel j
  let p := pairTerm h t
  let raw := rawCons h t
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let f := unaryAfter cellHead currentKey
  let g := unaryAfter cellTail currentKey
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) h t
  have key := rankKey (B := B) (Γ := Δ) p old
  have checked := unaryGraph cellGood currentKey (suc z) raw xs ⟨.conjunctionLeft cell⟩ key
  have headRead := unaryGraph cellHead currentKey h raw xs ⟨.conjunctionLeft (.conjunctionRight cell)⟩ key
  have tailRead := unaryGraph cellTail currentKey t raw xs ⟨.conjunctionRight (.conjunctionRight cell)⟩ key
  obtain ⟨hd,tl⟩ := exact_OpenRawConsBounds B β Δ h t
  have mHead := termAtOld F f p old h (mh.relabel j) table hd headRead
    (moveReport j Δ keep _ mh head left)
  have mTail := argsAtOld F g p old t (mt.relabel j) table tl tailRead
    (moveReport j Δ keep _ mt tail right)
  have joined := renameInto join j Δ keep
  simp only [programRename,binaryInputsRename] at joined
  have run := binaryGraph chosenCombine (typeAtChild f) (listAtChild g) (out.relabel j)
    (mh.relabel j) (mt.relabel j) xs joined mHead mTail
  exact successorBranchIntro (unaryAfter cellGood currentKey) (constantZero 4)
    (binaryAfter chosenCombine (typeAtChild f) (listAtChild g)) (out.relabel j) z xs checked run

theorem exact_OpenLambdaMeasure : OpenLambdaMeasure := by
  intro F B α Γ dom term m out bodyMeasure bump
  apply atLiteral F 2 [dom,term] out rfl
  intro β j Δ old keep fields p table
  let d := dom.relabel j
  let q := term.relabel j
  let fs := [d,q]
  let raw := rawCons (numeral 2) (packedBody fs)
  have reads := (packedNode (body := B) (Γ := Δ) (literal 1 2) (numeral 2) fs
    (literalGraph 2 ![raw])).2
  have bodyRead := fieldRead 2 1 fs q old reads.2.1
  have low := exact_PackedRawFieldBound B β Δ (numeral 2) fs q (by simp [fs])
  have child := termAtOld F (measureField 1) p old q (m.relabel j) table low bodyRead
    (moveReport j Δ keep _ m term bodyMeasure)
  exact unaryGraph lambdaBump (typeAtChild (measureField 1)) (out.relabel j) (m.relabel j)
    ![p,old,z,z] (moveReport j Δ keep _ out m bump) child

theorem exact_OpenAuxMeasure : OpenAuxMeasure := by
  intro F B α Γ dom cod fn arg mf ma out left right join
  apply atLiteral F 6 [dom,cod,fn,arg] out rfl
  intro β j Δ old keep fields p table
  let d := dom.relabel j
  let c := cod.relabel j
  let f := fn.relabel j
  let a := arg.relabel j
  let fs := [d,c,f,a]
  let raw := rawCons (numeral 6) (packedBody fs)
  have reads := (packedNode (body := B) (Γ := Δ) (literal 1 6) (numeral 6) fs
    (literalGraph 6 ![raw])).2
  have fnRead := fieldRead 6 2 fs f old reads.2.2.1
  have argRead := fieldRead 6 3 fs a old reads.2.2.2.1
  have fnLow := exact_PackedRawFieldBound B β Δ (numeral 6) fs f (by simp [fs])
  have argLow := exact_PackedRawFieldBound B β Δ (numeral 6) fs a (by simp [fs])
  have fnReport := termAtOld F (measureField 2) p old f (mf.relabel j) table fnLow fnRead
    (moveReport j Δ keep _ mf fn left)
  have argReport := termAtOld F (measureField 3) p old a (ma.relabel j) table argLow argRead
    (moveReport j Δ keep _ ma arg right)
  have joined := renameInto join j Δ keep
  simp only [programRename,binaryInputsRename] at joined
  exact binaryGraph chosenCombine (typeAtChild (measureField 2)) (typeAtChild (measureField 3))
    (out.relabel j) (mf.relabel j) (ma.relabel j) ![p,old,z,z] joined fnReport argReport

#print axioms exact_OpenOrdinaryMeasure
#print axioms exact_OpenNumberedMeasure
#print axioms exact_OpenArgsConsMeasure
#print axioms exact_OpenLambdaMeasure
#print axioms exact_OpenAuxMeasure

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsProofV1
