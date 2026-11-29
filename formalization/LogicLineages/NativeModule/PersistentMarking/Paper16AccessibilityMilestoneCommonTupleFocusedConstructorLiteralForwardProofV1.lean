module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen target1b5a9a6ec3e88937cbdbbd73ca472abf6f82c1275265172cd2ccf7b4d23763b5. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot sameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2 (contextWitness)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardTargetsV1 (focusedConstructorFallback)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorOwnForwardProofV1 (exact_OpenFocusedConstructorOwnForward)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields fixedSlots pairedChildren)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem same (i : Nat) (q w r value : OTerm α)
    (first : D B Γ (unary (field i) value q))
    (last : D B Γ (unary (field i) value r)) : D B Γ (bit (sameSlot i) ![q,w,r]) := by
  apply compositionValue equalityTest ![frameSlot i 0,frameSlot i 2] (suc z) ![q,w,r] ![value,value] (equalitySelf value)
  intro j
  exact Fin.cases (onTape (field i) 0 value ![q,w,r] first)
    (Fin.cases (onTape (field i) 2 value ![q,w,r] last) (fun k => Fin.elim0 k)) j

private theorem fixed (kept : List Nat) (q w r : OTerm α)
    (physical : ∀ i ∈ kept, D B Γ (bit (sameSlot i) ![q,w,r])) :
    D B Γ (bit (fixedSlots kept) ![q,w,r]) := by
  induction kept with
  | nil => exact literalGraph 1 ![q,w,r]
  | cons i rest ih =>
    exact conjunctionAccept _ _ ![q,w,r] (physical i (by simp))
      (ih (fun j h => physical j (List.mem_cons_of_mem _ h)))

private theorem fields (tag arity : Nat) (kept : List Nat) (q w r : OTerm α)
    (first : D B Γ (unary (nodeGood (literal 1 tag) arity) (suc z) q))
    (last : D B Γ (unary (nodeGood (literal 1 tag) arity) (suc z) r))
    (physical : ∀ i ∈ kept, D B Γ (bit (sameSlot i) ![q,w,r])) :
    D B Γ (bit (frameFields tag arity kept) ![q,w,r]) :=
  conjunctionAccept _ _ ![q,w,r] (onTape _ 0 (suc z) ![q,w,r] first)
    (conjunctionAccept _ _ ![q,w,r] (onTape _ 2 (suc z) ![q,w,r] last) (fixed kept q w r physical))

private theorem pair (focusProgram : Program 3) (tag slot : Nat) (q r position child left right a b : OTerm α)
    (first : D B Γ (unary (field slot) left q))
    (last : D B Γ (unary (field slot) right r))
    (focus : D B Γ (programGraph focusProgram (rawCons a b) ![position,left,right])) :
    D B Γ (programGraph (pairedWith focusProgram slot) (rawCons a b) ![q,contextWitness tag position child,r]) := by
  let w := contextWitness tag position child
  have positionRead : D B Γ (unary (field 0) position w) :=
    (packedNode (literal 1 tag) (numeral tag) [position,child] (literalGraph tag ![w])).2.1
  apply compositionValue focusProgram ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
    (rawCons a b) ![q,w,r] ![position,left,right] focus
  intro i
  exact Fin.cases (onTape (field 0) 1 position ![q,w,r] positionRead)
    (Fin.cases (onTape (field slot) 0 left ![q,w,r] first)
      (Fin.cases (onTape (field slot) 2 right ![q,w,r] last) (fun j => Fin.elim0 j))) i

private theorem head (tag : Nat) (fs : List (OTerm α)) :
    D B Γ (unary cellHead (numeral tag) (rawCons (numeral tag) (packedBody fs))) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral tag) (packedBody fs)
  exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩

theorem exact_OpenFocusedOrdinaryContextOwnForward : OpenFocusedOrdinaryContextOwnForward := by
  intro focusProgram P B α Γ h left right position a child b k focus accepted
  let q := NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 4 h left
  let r := NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 4 h right
  let w := contextWitness 2 position child
  have first := packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) [h,left] (literalGraph 4 ![q])
  have last := packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) [h,right] (literalGraph 4 ![r])
  have physical : D B Γ (bit (frameFields 4 2 [0]) ![q,w,r]) :=
    fields 4 2 [0] q w r first.1 last.1 (by
      intro i mem
      have equal : i = 0 := by simpa using mem
      subst i
      exact same 0 q w r h first.2.1 last.2.1)
  exact exact_OpenFocusedConstructorOwnForward focusProgram 2 4 2 1 [0] (Or.inl rfl) P B α Γ q r position a child b k
    (head 4 [h,left]) physical (pair focusProgram 2 1 q r position child left right a b first.2.2.1 last.2.2.1 focus) accepted

theorem exact_OpenFocusedNumberedBaseContextOwnForward : OpenFocusedNumberedBaseContextOwnForward := by
  intro focusProgram P B α Γ h t s keep left right position a child b k focus accepted
  let q := rawCons (numeral 5) (packedBody [h,t,s,left,keep])
  let r := rawCons (numeral 5) (packedBody [h,t,s,right,keep])
  let w := contextWitness 3 position child
  have first := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [h,t,s,left,keep] (literalGraph 5 ![q])
  have last := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [h,t,s,right,keep] (literalGraph 5 ![r])
  have physical : D B Γ (bit (frameFields 5 5 [0, 1, 2, 4]) ![q,w,r]) :=
    fields 5 5 [0, 1, 2, 4] q w r first.1 last.1 (by
      intro i mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with equal | equal | equal | equal
      · subst i
        exact same 0 q w r h first.2.1 last.2.1
      · subst i
        exact same 1 q w r t first.2.2.1 last.2.2.1
      · subst i
        exact same 2 q w r s first.2.2.2.1 last.2.2.2.1
      · subst i
        exact same 4 q w r keep first.2.2.2.2.2.1 last.2.2.2.2.2.1)
  exact exact_OpenFocusedConstructorOwnForward focusProgram 3 5 5 3 [0, 1, 2, 4] (Or.inr (Or.inl rfl)) P B α Γ q r position a child b k
    (head 5 [h,t,s,left,keep]) physical
    (pair focusProgram 3 3 q r position child left right a b first.2.2.2.2.1 last.2.2.2.2.1 focus) accepted

theorem exact_OpenFocusedNumberedExtraContextOwnForward : OpenFocusedNumberedExtraContextOwnForward := by
  intro focusProgram P B α Γ h t s keep left right position a child b k focus accepted
  let q := rawCons (numeral 5) (packedBody [h,t,s,keep,left])
  let r := rawCons (numeral 5) (packedBody [h,t,s,keep,right])
  let w := contextWitness 4 position child
  have first := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [h,t,s,keep,left] (literalGraph 5 ![q])
  have last := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [h,t,s,keep,right] (literalGraph 5 ![r])
  have physical : D B Γ (bit (frameFields 5 5 [0, 1, 2, 3]) ![q,w,r]) :=
    fields 5 5 [0, 1, 2, 3] q w r first.1 last.1 (by
      intro i mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with equal | equal | equal | equal
      · subst i
        exact same 0 q w r h first.2.1 last.2.1
      · subst i
        exact same 1 q w r t first.2.2.1 last.2.2.1
      · subst i
        exact same 2 q w r s first.2.2.2.1 last.2.2.2.1
      · subst i
        exact same 3 q w r keep first.2.2.2.2.1 last.2.2.2.2.1)
  exact exact_OpenFocusedConstructorOwnForward focusProgram 4 5 5 4 [0, 1, 2, 3] (Or.inr (Or.inr rfl)) P B α Γ q r position a child b k
    (head 5 [h,t,s,keep,left]) physical
    (pair focusProgram 4 4 q r position child left right a b first.2.2.2.2.2.1 last.2.2.2.2.2.1 focus) accepted

#print axioms exact_OpenFocusedOrdinaryContextOwnForward
#print axioms exact_OpenFocusedNumberedBaseContextOwnForward
#print axioms exact_OpenFocusedNumberedExtraContextOwnForward
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusedConstructorLiteralForwardProofV1
