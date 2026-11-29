module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans orderRight)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEarlierArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1 (exact_MatrixTermFromStage)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem belowPacked (x : OTerm α) (fields : List (OTerm α)) (member : x ∈ fields) :
    D B Γ (ltF x (packedBody fields)) := by
  induction fields with
  | nil => cases member
  | cons lead rest ih =>
    obtain ⟨head,tail⟩ := exact_OpenRawConsBounds B α Γ lead (packedBody rest)
    rcases List.mem_cons.mp member with equal | later
    · subst x
      exact head
    · exact strictTrans x (packedBody rest) (rawCons lead (packedBody rest)) (ih later) tail

private theorem earlierField (tag : Nat) (fields : List (OTerm α)) (x depth prior : OTerm α)
    (atKey : D B Γ (eqn (suc prior) (pairTerm depth (rawCons (numeral tag) (packedBody fields)))))
    (member : x ∈ fields) : D B Γ (ltF (pairTerm depth x) (suc prior)) := by
  let raw : OTerm α := rawCons (numeral tag) (packedBody fields)
  have later := (exact_OpenRawConsBounds B α Γ (numeral tag) (packedBody fields)).2
  have before : D B Γ (ltF x raw) := strictTrans x (packedBody fields) raw (belowPacked x fields member) later
  obtain ⟨order⟩ := (exact_OpenSingletonMatrixRank B α Γ).1 depth x raw before
  obtain ⟨key⟩ := atKey
  exact ⟨orderRight (pairTerm depth x) (symm key) order⟩

private theorem emitFields (xs : Fin 4 → OTerm α) (fields : List (Program 4 × OTerm α))
    (physical : ∀ p x, (p,x) ∈ fields → D B Γ (programGraph p x xs)) :
    D B Γ (programGraph ((fields.map Prod.fst).foldr consOf (constantZero 4))
      (packedBody (fields.map Prod.snd)) xs) := by
  induction fields with
  | nil => exact zeroConstantValue xs
  | cons p rest ih =>
    obtain ⟨P,value⟩ := p
    exact consOfGraph P ((rest.map Prod.fst).foldr consOf (constantZero 4)) value
      (packedBody (rest.map Prod.snd)) xs (physical P value (by simp))
      (ih (fun Q x mem => physical Q x (List.mem_cons_of_mem _ mem)))

private theorem emitNode (tag : Nat) (xs : Fin 4 → OTerm α) (fields : List (Program 4 × OTerm α))
    (physical : ∀ p x, (p,x) ∈ fields → D B Γ (programGraph p x xs)) :
    D B Γ (programGraph (matrixNode tag (fields.map Prod.fst))
      (rawCons (numeral tag) (packedBody (fields.map Prod.snd))) xs) :=
  consOfGraph (literal 4 tag) ((fields.map Prod.fst).foldr consOf (constantZero 4)) (numeral tag)
    (packedBody (fields.map Prod.snd)) xs (literalGraph tag xs) (emitFields xs fields physical)

private theorem selectRoute (tag arity : Nat) (selected : Program 4)
    (pre post : List (Nat × Nat × Program 4)) (raw out : OTerm α) (xs : Fin 4 → OTerm α)
    (source : D B Γ (programGraph matrixRaw raw xs))
    (tagged : D B Γ (unary cellHead (numeral tag) raw))
    (shape : D B Γ (unary (header tag arity) (suc z) raw))
    (earlier : ∀ row ∈ pre, tag ≠ row.1)
    (actual : D B Γ (programGraph selected out xs)) :
    D B Γ (programGraph (matrixRoute (pre ++ (tag,arity,selected)::post)) out xs) := by
  induction pre with
  | nil =>
    have yes := unaryGraph (nodeGood (literal 1 tag) arity) matrixRaw (suc z) raw xs shape source
    exact successorBranchIntro (matrixTermProbe tag arity) (matrixRoute post) selected out z xs yes actual
  | cons row rest ih =>
    obtain ⟨t,a,P⟩ := row
    have no := headerReject tag t a (earlier (t,a,P) (by simp)) raw tagged
    have atTape := unaryGraph (nodeGood (literal 1 t) a) matrixRaw z raw xs no source
    exact zeroBranchIntro (matrixTermProbe t a) (matrixRoute (rest ++ (tag,arity,selected)::post))
      P out xs atTape (ih (fun q found => earlier q (List.mem_cons_of_mem _ found)))

private def precedingOrdinary (bound : Program 3) : List (Nat × Nat × Program 4) :=
  [(0,2,matrixRaw),(1,2,matrixBound bound),(2,2,matrixLambda),(3,1,matrixRaw)]

set_option maxHeartbeats 400000 in
theorem exact_MatrixProjectedOrdinaryAtTape : MatrixProjectedOrdinaryAtTape := by
  intro bound B α Γ prior old input depth head args childArgs R raw atKey table child
  let tape : Fin 4 → OTerm α := ![prior,old,input,z]
  let fields := [head,args]
  let argsCode := matrixChildArgs matrixDepth (matrixField 1)
  let rebuilt := namedTerm 4 head childArgs
  obtain ⟨d,r⟩ := exact_MatrixStageKeys B α Γ prior old input depth raw atKey
  have parsed := packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) fields
    (literalGraph 4 ![raw])
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 4) (packedBody fields)
  have tag : D B Γ (unary cellHead (numeral 4) raw) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have h := unaryGraph (field 0) matrixRaw head raw tape parsed.2.1 r
  have a := unaryGraph (field 1) matrixRaw args raw tape parsed.2.2.1 r
  have lower : D B Γ (ltF (pairTerm depth args) (suc prior)) :=
    earlierField 4 fields args depth prior atKey (by simp [fields])
  have sub : D B Γ (programGraph argsCode childArgs tape) :=
    exact_MatrixEarlierArgumentValue bound matrixDepth (matrixField 1) B α Γ prior old input depth args
      childArgs table lower d a child
  have dest : D B Γ (programGraph matrixOrdinary rebuilt tape) :=
    emitNode 4 tape [(matrixField 0,head),(argsCode,childArgs)] (by
      intro p x possible
      simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
      rcases possible with same | same
      · cases same; exact h
      · cases same; exact sub)
  exact selectRoute 4 2 matrixOrdinary (precedingOrdinary bound)
    [(5,5,matrixNumbered),(6,4,matrixAuxiliary)] raw rebuilt tape r tag parsed.1
    (by intro row mem; simp [precedingOrdinary] at mem; rcases mem with e|e|e|e <;> subst row <;> simp)
    dest

set_option maxHeartbeats 400000 in
theorem exact_MatrixProjectedNumberedAtTape : MatrixProjectedNumberedAtTape := by
  intro bound B α Γ prior old input depth head ty ident left right leftArgs rightArgs
    R raw atKey table leftRow rightRow
  let tape : Fin 4 → OTerm α := ![prior,old,input,z]
  let fields := [head,ty,ident,left,right]
  let lCode := matrixChildArgs matrixDepth (matrixField 3)
  let rCode := matrixChildArgs matrixDepth (matrixField 4)
  let rebuilt := numberedTerm head ty ident leftArgs rightArgs
  obtain ⟨d,r⟩ := exact_MatrixStageKeys B α Γ prior old input depth raw atKey
  have parsed := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) fields
    (literalGraph 5 ![raw])
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 5) (packedBody fields)
  have tag : D B Γ (unary cellHead (numeral 5) raw) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have h := unaryGraph (field 0) matrixRaw head raw tape parsed.2.1 r
  have t := unaryGraph (field 1) matrixRaw ty raw tape parsed.2.2.1 r
  have i := unaryGraph (field 2) matrixRaw ident raw tape parsed.2.2.2.1 r
  have l := unaryGraph (field 3) matrixRaw left raw tape parsed.2.2.2.2.1 r
  have rr := unaryGraph (field 4) matrixRaw right raw tape parsed.2.2.2.2.2.1 r
  have lowerL : D B Γ (ltF (pairTerm depth left) (suc prior)) :=
    earlierField 5 fields left depth prior atKey (by simp [fields])
  have lowerR : D B Γ (ltF (pairTerm depth right) (suc prior)) :=
    earlierField 5 fields right depth prior atKey (by simp [fields])
  have leftSub : D B Γ (programGraph lCode leftArgs tape) :=
    exact_MatrixEarlierArgumentValue bound matrixDepth (matrixField 3) B α Γ prior old input depth left
      leftArgs table lowerL d l leftRow
  have rightSub : D B Γ (programGraph rCode rightArgs tape) :=
    exact_MatrixEarlierArgumentValue bound matrixDepth (matrixField 4) B α Γ prior old input depth right
      rightArgs table lowerR d rr rightRow
  have dest : D B Γ (programGraph matrixNumbered rebuilt tape) :=
    emitNode 5 tape [(matrixField 0,head),(matrixField 1,ty),(matrixField 2,ident),
      (lCode,leftArgs),(rCode,rightArgs)] (by
      intro p x possible
      simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
      rcases possible with same|same|same|same|same <;> cases same
      · exact h
      · exact t
      · exact i
      · exact leftSub
      · exact rightSub)
  exact selectRoute 5 5 matrixNumbered (precedingOrdinary bound ++ [(4,2,matrixOrdinary)])
    [(6,4,matrixAuxiliary)] raw rebuilt tape r tag parsed.1
    (by intro row mem; simp [precedingOrdinary] at mem; rcases mem with e|e|e|e|e <;> subst row <;> simp)
    dest

private theorem literalRank (tag : Nat) (fields : List (OTerm α)) (depth : OTerm α) :
    D B Γ (ltF z (pairTerm depth (rawCons (numeral tag) (packedBody fields)))) := by
  let q := rawCons (numeral tag) (packedBody fields)
  have pos : D B Γ (ltF z q) := zeroBelowSuccessor (pairTerm (numeral tag) (packedBody fields))
  exact strictWeakTrans z q (pairTerm depth q) pos (exact_OpenRawConsBounds B α Γ depth q).2

theorem exact_MatrixProjectedOrdinary : MatrixProjectedOrdinary := by
  intro bound B α Γ input depth head args result mapped
  let raw := namedTerm 4 head args
  let out := namedTerm 4 head result
  apply exact_MatrixTermFromStage bound B α Γ input depth raw out (literalRank 4 [head,args] depth)
  intro β j Δ prior old keep key table
  simp only [raw,namedRename] at key
  have adjusted := renameInto mapped j Δ keep
  simp only [programRename,tripleInputsRename] at adjusted
  simpa only [out,namedRename] using
    exact_MatrixProjectedOrdinaryAtTape bound B β Δ prior old (input.relabel j) (depth.relabel j)
      (head.relabel j) (args.relabel j) (result.relabel j) key table adjusted

theorem exact_MatrixProjectedNumbered : MatrixProjectedNumbered := by
  intro bound B α Γ input depth head ty ident left right l r mappedL mappedR
  let raw := numberedTerm head ty ident left right
  let out := numberedTerm head ty ident l r
  apply exact_MatrixTermFromStage bound B α Γ input depth raw out
    (literalRank 5 [head,ty,ident,left,right] depth)
  intro β j Δ prior old keep key table
  simp only [raw,numberedRename] at key
  have adjustedL := renameInto mappedL j Δ keep
  have adjustedR := renameInto mappedR j Δ keep
  simp only [programRename,tripleInputsRename] at adjustedL adjustedR
  simpa only [out,numberedRename] using
    exact_MatrixProjectedNumberedAtTape bound B β Δ prior old (input.relabel j) (depth.relabel j)
      (head.relabel j) (ty.relabel j) (ident.relabel j) (left.relabel j) (right.relabel j)
      (l.relabel j) (r.relabel j) key table adjustedL adjustedR

#print axioms exact_MatrixProjectedOrdinaryAtTape
#print axioms exact_MatrixProjectedNumberedAtTape
#print axioms exact_MatrixProjectedOrdinary
#print axioms exact_MatrixProjectedNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
