module
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopRowsProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target881b3f7d587cbf09766e8d71d5c23c6fd09e88c58c672c9355d0bd694a4bccf7. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindTerm varBind nextTerm z)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne pairedPrefix)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopRowsProofV1 (prefixBaseRow prefixSuccRow)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem prefixAllRows (count : OTerm α) : D B Γ (prefixRow count) := by
  let theta : Formula (α ⊕ Fin 1) := prefixRow (.var (.inr 0))
  have hz : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,prefixRowInstantiate,varBind] using (prefixBaseRow (B := B) (Γ := Γ))
  have hs : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have h := prefixSuccRow (B := B) (Γ := theta :: Γ.map weaken) (.var (.inr (0 : Fin 1)))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,prefixRowSuccessor,nextTerm,Term.subst,Sum.elim_inr] using h
  obtain ⟨zero⟩ := hz
  obtain ⟨step⟩ := hs
  have h := Derivation.universalElimination (emb count) (natInduction theta zero step)
  simpa only [theta,prefixRowInstantiate,varBind] using (Nonempty.intro h)

theorem exact_OpenContextPrefixFromLoop : OpenContextPrefixFromLoop := by
  intro B α Γ count left right out run
  obtain ⟨rule⟩ := prefixRowUse count left right out (prefixAllRows count)
  obtain ⟨held⟩ := run
  exact ⟨Derivation.implicationElimination rule held⟩

theorem exact_OpenContextPrefixToLoop : OpenContextPrefixToLoop := by
  intro B α Γ count left right out run
  apply programCases (tickLoop skipOne) ![count,rawCons left right] _
  intro β j Δ value keep computed
  simp only [programRename,binaryInputsRename,rawConsRename] at computed ⊢
  have known := exact_OpenContextPrefixFromLoop B β Δ (count.relabel j) (left.relabel j) (right.relabel j) value computed
  have actual := renameInto run j Δ keep
  simp only [programRename,tripleInputsRename] at actual
  have equal := valueUnique pairedPrefix value (out.relabel j) ![count.relabel j,left.relabel j,right.relabel j] known actual
  exact outputTransport (tickLoop skipOne) value (out.relabel j)
    ![count.relabel j,rawCons (left.relabel j) (right.relabel j)] equal computed
#print axioms prefixAllRows
#print axioms exact_OpenContextPrefixFromLoop
#print axioms exact_OpenContextPrefixToLoop
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
