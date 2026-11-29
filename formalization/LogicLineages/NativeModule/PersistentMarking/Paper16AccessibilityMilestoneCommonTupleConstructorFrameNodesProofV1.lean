module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (nodeAtCases equalityAt moveBit)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (Reports packedBody moveReports rawConsRename packedBodyRename)
open NumberedWindowInternalSparseRawFunctionFrame (sameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (fixedSlots frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
  (exact_OpenLiteralFrameGuards exact_OpenLiteralFrameSlot)
open Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keptSlot (kept : List Nat) (n : Nat) (xs : Fin 3 → OTerm α)
    (member : n ∈ kept) (held : D B Γ (bit (fixedSlots kept) xs)) :
    D B Γ (bit (sameSlot n) xs) := by
  induction kept with
  | nil => exact (List.not_mem_nil member).elim
  | cons first rest ih =>
    obtain ⟨parts⟩ := conjunctionRecover (sameSlot first) (fixedSlots rest) xs held
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨Derivation.conjunctionLeft parts⟩
    · exact ih tail ⟨Derivation.conjunctionRight parts⟩

theorem exact_OpenConstructorFrameNodes : OpenConstructorFrameNodes := by
  intro tag arity kept B α Γ q w r goal held use
  obtain ⟨leftGate,rightGate,fixed⟩ := exact_OpenLiteralFrameGuards tag arity kept B α Γ ![q,w,r] held
  apply nodeAtCases tag arity 0 ![q,w,r] goal leftGate
  intro β j Δ left keep leftSize leftShape leftReports
  change D B Δ (eqn (q.relabel j) (rawCons (numeral tag) (packedBody left))) at leftShape
  change Reports B Δ (q.relabel j) cellTail left at leftReports
  have gate := moveBit _ q w r j Δ keep rightGate
  apply nodeAtCases tag arity 2 ![q.relabel j,w.relabel j,r.relabel j] (goal.relabel j) gate
  intro γ k Ω right stay rightSize rightShape rightReports
  change D B Ω (eqn ((r.relabel j).relabel k) (rawCons (numeral tag) (packedBody right))) at rightShape
  change Reports B Ω ((r.relabel j).relabel k) cellTail right at rightReports
  let m := k ∘ j
  let ls := left.map (fun t => t.relabel k)
  have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
  have lhs : D B Ω (eqn (q.relabel m) (rawCons (numeral tag) (packedBody ls))) := by
    simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,Term.relabel_relabel,m,ls]
      using renameInto leftShape k Ω stay
  have rhs : D B Ω (eqn (r.relabel m) (rawCons (numeral tag) (packedBody right))) := by
    simpa only [Term.relabel_relabel,m] using rightShape
  have lhsReports : Reports B Ω (q.relabel m) cellTail ls := by
    simpa only [Term.relabel_relabel,m,ls] using moveReports k Ω stay (q.relabel j) cellTail left leftReports
  have rhsReports : Reports B Ω (r.relabel m) cellTail right := by
    simpa only [Term.relabel_relabel,m] using rightReports
  have same := moveBit (fixedSlots kept) q w r m Ω retained fixed
  have each (n : Nat) (hl : n < ls.length) (hr : n < right.length) (member : n ∈ kept) :
      D B Ω (eqn ls[n] right[n]) := by
    have a := exact_OpenLiteralFrameSlot B γ Ω ![q.relabel m,w.relabel m,r.relabel m] 0 ls n hl lhsReports
    have b := exact_OpenLiteralFrameSlot B γ Ω ![q.relabel m,w.relabel m,r.relabel m] 2 right n hr rhsReports
    exact equalityAt _ n ls[n] right[n] a b (keptSlot kept n _ member same)
  have result := use γ m Ω ls right retained (by simpa only [ls,List.length_map] using leftSize)
    rightSize lhs rhs lhsReports rhsReports each
  simpa only [m,formulaRelabelComposition] using result
#print axioms exact_OpenConstructorFrameNodes
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesProofV1
