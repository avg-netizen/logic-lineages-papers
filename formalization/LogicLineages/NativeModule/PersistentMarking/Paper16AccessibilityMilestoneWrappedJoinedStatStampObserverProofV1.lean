module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target SHA-256 bf8ad0ae294e84ccd2e82f61ea49ee365d6781e4948a715c3eea5479b0eec419. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus (Formula Derivation)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (emitNumbered labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (stampRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (stampLeast)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverTargetsV2

attribute [local irreducible] programGraph
variable {B : LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators.Positive (Fin 1)}
variable {α : Type} {Γ : List (Formula α)}

private theorem labelRename {β : Type} (h t k bs es : OTerm α) (j : α → β) :
    (labelOutput h t k bs es).relabel j =
      labelOutput (h.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

private theorem consTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem descriptorValue (p : Program 1) (fields : OTerm α) (xs : Fin 3 → OTerm α) (out : OTerm α)
    (headRead : D B Γ (programGraph (frameSlot 0 2) fields xs))
    (part : D B Γ (unary p out fields)) :
    D B Γ (programGraph (stampDescriptorField p) out xs) :=
  compositionValue p (fun _ : Fin 1 => frameSlot 0 2) out xs ![fields] part
    (fun i => Fin.cases headRead (fun j => Fin.elim0 j) i)

private theorem emitGraph (p t k b e : Program 3) (xs : Fin 3 → OTerm α)
    (f ty stamp bs es : OTerm α)
    (head : D B Γ (programGraph p f xs)) (type : D B Γ (programGraph t ty xs))
    (label : D B Γ (programGraph k stamp xs)) (base : D B Γ (programGraph b bs xs))
    (extra : D B Γ (programGraph e es xs)) :
    D B Γ (programGraph (emitNumbered p t k b e) (labelOutput f ty stamp bs es) xs) := by
  have e' := consOfGraph e (constantZero 3) es z xs extra (constantZeroValue xs)
  have b' := consOfGraph b _ bs _ xs base e'
  have k' := consOfGraph k _ stamp _ xs label b'
  have t' := consOfGraph t _ ty _ xs type k'
  have f' := consOfGraph p _ f _ xs head t'
  exact consOfGraph (literal 3 5) _ (numeral 5) _ xs (literalGraph 5 xs) f'

private theorem reconstruct (binders ctx ty head stored stamp bs es q : OTerm α)
    (wrap : D B Γ (statLambdaWrapGraph q binders (labelOutput head stored stamp bs es))) :
    D B Γ (programGraph stampWrappedTerm q
      ![ctx,ty,labelOutput (rawCons binders head) stored stamp bs es]) := by
  let descriptor := rawCons binders head
  let raw := labelOutput descriptor stored stamp bs es
  let xs : Fin 3 → OTerm α := ![ctx,ty,raw]
  let physical := labelOutput head stored stamp bs es
  let emit := emitNumbered (stampDescriptorField cellTail)
    (frameSlot 1 2) (frameSlot 2 2) (frameSlot 3 2) (frameSlot 4 2)
  have reports := (packedNode (literal 1 5) (numeral 5) [descriptor,stored,stamp,bs,es]
    (literalGraph (body := B) (Γ := Γ) 5 ![raw])).2
  have picked := onTape (field 0) 2 descriptor xs reports.1
  obtain ⟨names⟩ := canonicalCell (body := B) (Γ := Γ) binders head
  have listRead := descriptorValue cellHead descriptor xs binders picked
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight names)⟩
  have headRead := descriptorValue cellTail descriptor xs head picked
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight names)⟩
  have rendered := emitGraph (stampDescriptorField cellTail) (frameSlot 1 2) (frameSlot 2 2)
    (frameSlot 3 2) (frameSlot 4 2) xs head stored stamp bs es headRead
    (onTape (field 1) 2 stored xs reports.2.1) (onTape (field 2) 2 stamp xs reports.2.2.1)
    (onTape (field 3) 2 bs xs reports.2.2.2.1) (onTape (field 4) 2 es xs reports.2.2.2.2.1)
  have physicalWrap : D B Γ (programGraph statLambdaWrap q ![binders,physical]) := by
    simpa only [statLambdaWrapGraph,statLambdaWrap,recGraph,consTape,physical] using wrap
  apply compositionValue statLambdaWrap ![stampDescriptorField cellHead,emit] q xs ![binders,physical] physicalWrap
  exact fun i => Fin.cases listRead (Fin.cases rendered (fun j => Fin.elim0 j)) i

theorem exact_StatStampObserverIntro : StatStampObserverIntro := by
  intro L B α Γ binders ctx ty head stored stamp bs es q key wrapped least
  let xs : Fin 3 → OTerm α := ![ctx,ty,labelOutput (rawCons binders head) stored stamp bs es]
  have atTerm := reconstruct binders ctx ty head stored stamp bs es q wrapped
  change D B Γ (programGraph (stampWrappedLeast L) (suc key) xs)
  unfold stampWrappedLeast
  apply compositionValue L ![.projection 0,.projection 1,stampWrappedTerm] (suc key) xs ![ctx,ty,q] least
  exact fun i => Fin.cases (projectionValue 0 xs)
    (Fin.cases (projectionValue 1 xs) (Fin.cases atTerm (fun j => Fin.elim0 j))) i

set_option maxHeartbeats 680000 in
theorem exact_OpenStatStampObserver : OpenStatStampObserver := by
  intro L B α Γ binders ctx ty head stored stamp bs es key goal observed use
  let physical := labelOutput head stored stamp bs es
  apply programCases statLambdaWrap ![binders,physical] goal
  intro β j Δ q keep walked
  rw [binaryInputsRename] at walked
  let bind := binders.relabel j
  let c := ctx.relabel j
  let t := ty.relabel j
  let f := head.relabel j
  let u := stored.relabel j
  let n := stamp.relabel j
  let left := bs.relabel j
  let right := es.relabel j
  let xs : Fin 3 → OTerm β := ![c,t,labelOutput (rawCons bind f) u n left right]
  have wrap : D B Δ (statLambdaWrapGraph q bind (labelOutput f u n left right)) := by
    simpa only [statLambdaWrapGraph,statLambdaWrap,recGraph,consTape,physical,labelRename,bind,f,u,n,left,right] using walked
  have saw := renameInto observed j Δ keep
  rw [stampRename,rawConsRename] at saw
  have formed := reconstruct bind c t f u n left right q wrap
  have least : D B Δ (programGraph L (suc (key.relabel j)) ![c,t,q]) := by
    apply compositionRecover L ![.projection 0,.projection 1,stampWrappedTerm]
      (suc (key.relabel j)) xs ![c,t,q] saw
    exact fun i => Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (Fin.cases formed (fun k => Fin.elim0 k))) i
  exact use β j Δ q keep wrap least

#print axioms exact_StatStampObserverIntro
#print axioms exact_OpenStatStampObserver

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverProofV1
