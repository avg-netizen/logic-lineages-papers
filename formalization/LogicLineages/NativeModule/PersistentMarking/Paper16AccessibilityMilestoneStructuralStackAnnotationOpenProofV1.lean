module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Read a known annotation from the actual original syntactic fields.
Frozen target SHA-256 `7a29180b251da688f7e1de950bb5f4e86b91ba2dd93d27cd3bcc5a0a95a570de`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue successorValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBody packedBodyRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1 (rawConstructorArity)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1 (exact_RawConstructorRoute)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1 (exact_OpenRawRankBuild)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def arms (D : Program 1) : Fin 7 → Program 4 :=
  let a := unaryAfter (field 0) currentKey
  let b := unaryAfter (field 1) currentKey
  ![a,a,binaryAfter fieldCons a (typeAtChild b),a,unaryAfter D a,b,b]

private theorem rankKey (p old : OTerm α) :
    G B Γ currentKey (suc p) ![p,old,z,z] :=
  unaryGraph .succ (.projection 0) (suc p) p ![p,old,z,z] (successorValue ![p])
    (projectionValue 0 ![p,old,z,z])

private theorem atLiteral (F D : Program 1) (tag : Fin 7) (fields : List (OTerm α))
    (out : OTerm α) (arity : fields.length = rawConstructorArity tag)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      let fs := fields.map (fun t => t.relabel j)
      let p := pairTerm (numeral tag.val) (packedBody fs)
      G B Δ (scratchTable annotationBase (annotationStage F D)) old ![p,z,z] →
      G B Δ (arms D tag) (out.relabel j) ![p,old,z,z]) :
    G B Γ (annType F D) out ![rawCons (numeral tag.val) (packedBody fields)] := by
  let prior := pairTerm (numeral tag.val) (packedBody fields)
  apply exact_OpenRawRankBuild annotationBase (annotationStageType F D) annotationStageArgs true
    B α Γ prior out
  intro β j Δ old keep table
  simp only [prior,typedPairRename,numeralRename,packedBodyRename] at table ⊢
  let fs := fields.map (fun t => t.relabel j)
  let p := pairTerm (numeral tag.val) (packedBody fs)
  have arity' : fs.length = rawConstructorArity tag := by simp only [fs,List.length_map,arity]
  exact (exact_RawConstructorRoute (unaryAfter F currentKey) (arms D) tag B β Δ p old
    (out.relabel j) fs arity' (rankKey p old)).mpr (step β j Δ old keep table)

private theorem headField (tag : Nat) (v : OTerm α) (fields : List (OTerm α)) (old : OTerm α) :
    let raw := rawCons (numeral tag) (packedBody (v::fields))
    let p := pairTerm (numeral tag) (packedBody (v::fields))
    G B Γ (unaryAfter (field 0) currentKey) v ![p,old,z,z] := by
  intro raw p
  have data := (packedNode (body := B) (Γ := Γ) (literal 1 tag) (numeral tag) (v::fields) (literalGraph tag ![raw])).2
  exact unaryGraph (field 0) currentKey v raw ![p,old,z,z] data.1 (rankKey p old)

private theorem nextField (tag : Nat) (v w : OTerm α) (fields : List (OTerm α)) (old : OTerm α) :
    let raw := rawCons (numeral tag) (packedBody (v::w::fields))
    let p := pairTerm (numeral tag) (packedBody (v::w::fields))
    G B Γ (unaryAfter (field 1) currentKey) w ![p,old,z,z] := by
  intro raw p
  have data := (packedNode (body := B) (Γ := Γ) (literal 1 tag) (numeral tag) (v::w::fields) (literalGraph tag ![raw])).2
  exact unaryGraph (field 1) currentKey w raw ![p,old,z,z] data.2.1 (rankKey p old)

theorem exact_AnnotationAtomicTerms : AnnotationAtomicTerms := by
  intro F D B α Γ ty name
  refine ⟨?_,?_,?_⟩
  · apply atLiteral F D 0 [ty,name] ty rfl
    intro β j Δ old keep fs p table
    exact headField 0 (ty.relabel j) [name.relabel j] old
  · apply atLiteral F D 1 [ty,name] ty rfl
    intro β j Δ old keep fs p table
    exact headField 1 (ty.relabel j) [name.relabel j] old
  · apply atLiteral F D 3 [ty] ty rfl
    intro β j Δ old keep fs p table
    exact headField 3 (ty.relabel j) [] old

theorem exact_AnnotationHeadTerms : AnnotationHeadTerms := by
  intro F D B α Γ h ty mark base extras
  constructor
  · intro declaration
    apply atLiteral F D 4 [h,base] ty rfl
    intro β j Δ old keep fs p table
    have read := renameInto declaration j Δ keep
    simp only [programRename,oneRename] at read
    exact unaryGraph D (unaryAfter (field 0) currentKey) (ty.relabel j) (h.relabel j) ![p,old,z,z]
      read (headField 4 (h.relabel j) [base.relabel j] old)
  · apply atLiteral F D 5 [h,ty,mark,base,extras] ty rfl
    intro β j Δ old keep fs p table
    exact nextField 5 (h.relabel j) (ty.relabel j) [mark.relabel j,base.relabel j,extras.relabel j] old

theorem exact_AnnotationApplicationTerm : AnnotationApplicationTerm := by
  intro F D B α Γ dom cod fn arg
  apply atLiteral F D 6 [dom,cod,fn,arg] cod rfl
  intro β j Δ old keep fs p table
  exact nextField 6 (dom.relabel j) (cod.relabel j) [fn.relabel j,arg.relabel j] old

theorem exact_AnnotationLambdaTerm : AnnotationLambdaTerm := by
  intro F D B α Γ dom child cod held
  apply atLiteral F D 2 [dom,child] (rawCons dom cod) rfl
  intro β j Δ old keep fs p table
  let d := dom.relabel j
  let q := child.relabel j
  let c := cod.relabel j
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let readDom := unaryAfter (field 0) currentKey
  let readBody := unaryAfter (field 1) currentKey
  have moved := renameInto held j Δ keep
  simp only [programRename,oneRename] at moved
  have smaller := exact_PackedRawFieldBound B β Δ (numeral 2) [d,q] q (by simp)
  have actual := (exact_RawRankColumnLookup annotationBase (annotationStage F D)
    readBody cellHead B β Δ p old q c table smaller (nextField 2 d q [] old)).mpr moved
  simp only [rawConsRename]
  exact binaryGraph fieldCons readDom (typeAtChild readBody) (rawCons d c) d c xs
    (consGraph d c) (headField 2 d [q] old) actual

theorem exact_AnnotationListCons : AnnotationListCons := by
  intro F D B α Γ head tail ty tys left right
  apply exact_OpenRawRankBuild annotationBase (annotationStageType F D) annotationStageArgs false
    B α Γ (pairTerm head tail) (rawCons ty tys)
  intro β j Δ old keep table
  simp only [typedPairRename] at table ⊢
  let h := head.relabel j
  let t := tail.relabel j
  let a := ty.relabel j
  let b := tys.relabel j
  let p := pairTerm h t
  let raw := rawCons h t
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let f := unaryAfter cellHead currentKey
  let g := unaryAfter cellTail currentKey
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) h t
  have key := rankKey (B := B) (Γ := Δ) p old
  have good := unaryGraph cellGood currentKey (suc z) raw xs ⟨.conjunctionLeft cell⟩ key
  have hf := unaryGraph cellHead currentKey h raw xs ⟨.conjunctionLeft (.conjunctionRight cell)⟩ key
  have tg := unaryGraph cellTail currentKey t raw xs ⟨.conjunctionRight (.conjunctionRight cell)⟩ key
  have headTy := renameInto left j Δ keep
  have tailTys := renameInto right j Δ keep
  simp only [programRename,oneRename] at headTy tailTys
  obtain ⟨hb,tb⟩ := exact_OpenRawConsBounds B β Δ h t
  have runHead := (exact_RawRankColumnLookup annotationBase (annotationStage F D)
    f cellHead B β Δ p old h a table hb hf).mpr headTy
  have runTail := (exact_RawRankColumnLookup annotationBase (annotationStage F D)
    g cellTail B β Δ p old t b table tb tg).mpr tailTys
  have built := binaryGraph fieldCons (typeAtChild f) (listAtChild g) (rawCons a b) a b xs
    (consGraph a b) runHead runTail
  simp only [rawConsRename]
  exact successorBranchIntro (unaryAfter cellGood currentKey) (constantZero 4)
    (binaryAfter fieldCons (typeAtChild f) (listAtChild g)) (rawCons a b) z xs good built

#print axioms exact_AnnotationAtomicTerms
#print axioms exact_AnnotationHeadTerms
#print axioms exact_AnnotationApplicationTerm
#print axioms exact_AnnotationLambdaTerm
#print axioms exact_AnnotationListCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
