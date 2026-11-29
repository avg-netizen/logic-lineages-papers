module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `15d6768e231f46e2ec6b525bfe7cbfecdc07577e88e53697b38d0eaac4253d1a`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue compositionValue valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
  (emitChildren childFrame pairedChildren)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenProofV1 (exact_ContextChildFrameParts)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenPairedFocusErase (focus : Program 3) (erase : FocusErase focus)
    (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r n : OTerm α)
    (held : D B Γ (programGraph (pairedWith focus slot) (suc n) ![q,w,r])) :
    D B Γ (programGraph (pairedChildren slot) (suc n) ![q,w,r]) := by
  let reads := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  apply programCompositionCases focus reads (suc n) ![q,w,r] _ held
  intro β j ys Δ keep report values
  simp only [programRename,tripleInputsRename,sucRelabel]
  simp only [sucRelabel] at report
  exact compositionValue contextFocus reads (suc (n.relabel j)) ![q.relabel j,w.relabel j,r.relabel j] ys
    (erase B β Δ ys (n.relabel j) report)
    (by intro i; simpa only [tripleInputsRename] using values i)

theorem exact_OpenGuardedChildFrameParts : OpenGuardedChildFrameParts := by
  intro focusProgram erase slot B α Γ q w r n goal held use
  let control : Program 2 := .projection 0
  let emit := branch control (constantZero 2) emitChildren
  let focus := pairedWith focusProgram slot
  let reads := ![focus,frameSlot 1 1]
  apply programCompositionCases emit reads (suc n) ![q,w,r] goal held
  intro β j ys Δ retain built fields
  have assembled : D B Δ (programGraph emit (suc (n.relabel j)) ys) := by
    simpa only [sucRelabel] using built
  apply optionGraphCases control ys (goal.relabel j)
  · intro γ k Θ keep zero
    let zs : Fin 2 → OTerm γ := fun i => (ys i).relabel k
    have moved := renameInto assembled k Θ keep
    simp only [programRename,sucRelabel] at moved
    have impossible := zeroBranchElim control (constantZero 2) emitChildren
      (suc ((n.relabel j).relabel k)) zs zero moved
    obtain ⟨e⟩ := valueUnique (constantZero 2) _ z zs impossible (constantZeroValue zs)
    exact ⟨Derivation.explosion (sucNeZeroApply e)⟩
  · intro γ k Θ p keep positive
    let move := k ∘ j
    let q' := q.relabel move
    let w' := w.relabel move
    let r' := r.relabel move
    let n' := n.relabel move
    let zs : Fin 2 → OTerm γ := fun i => (ys i).relabel k
    let xs : Fin 3 → OTerm γ := ![q',w',r']
    have picked := valueUnique control (zs 0) (suc p) zs (projectionValue 0 zs) positive
    have readBoth (i : Fin 2) : D B Θ (programGraph (reads i) (zs i) xs) := by
      have h := renameInto (fields i) k Θ keep
      simpa only [programRename,tripleInputsRename,Term.relabel_relabel,q',w',r',move,zs,xs] using h
    have newPair : D B Θ (programGraph focus (suc p) xs) :=
      outputTransport focus (zs 0) (suc p) xs picked (readBoth 0)
    have oldPair := exact_OpenPairedFocusErase focusProgram erase slot B γ Θ q' w' r' p newPair
    have oldAtOriginal : D B Θ (programGraph (pairedChildren slot) (zs 0) xs) :=
      outputTransport (pairedChildren slot) (suc p) (zs 0) xs (picked.map symm) oldPair
    have emitReport : D B Θ (programGraph emit (suc n') zs) := by
      have h := renameInto assembled k Θ keep
      simpa only [programRename,sucRelabel,Term.relabel_relabel,n',move,zs] using h
    have original : D B Θ (programGraph (childFrame slot) (suc n') xs) := by
      apply compositionValue emit ![pairedChildren slot,frameSlot 1 1] (suc n') xs zs emitReport
      intro i
      exact Fin.cases oldAtOriginal (Fin.cases (readBoth 1) (fun e => Fin.elim0 e)) i
    apply exact_ContextChildFrameParts slot B γ Θ q' w' r' n' ((goal.relabel j).relabel k) original
    intro δ l Ω a witness b further exactFrame originalPair witnessRead
    let targetMap := l ∘ move
    let ws : Fin 3 → OTerm δ := ![q.relabel targetMap,w.relabel targetMap,r.relabel targetMap]
    have keeps (f : Formula α) (hf : f ∈ Γ) : f.relabel targetMap ∈ Ω := by
      simpa only [formulaRelabelComposition,Function.comp_assoc,move,targetMap] using
        further _ (keep _ (retain f hf))
    have originalFirst := renameInto oldPair l Ω further
    have checkedFirst := renameInto newPair l Ω further
    simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel,q',w',r',move,targetMap,xs] at originalFirst checkedFirst
    have same := valueUnique (pairedChildren slot) (suc (p.relabel l)) (rawCons a b) ws
      originalFirst (by simpa only [ws,q',w',r',Term.relabel_relabel,targetMap] using originalPair)
    have exactChecked := outputTransport focus (suc (p.relabel l)) (rawCons a b) ws same checkedFirst
    simp only [formulaRelabelComposition,Function.comp_assoc]
    exact use δ targetMap Ω a witness b keeps
      (by simpa only [n',Term.relabel_relabel,targetMap] using exactFrame)
      exactChecked (by simpa only [q',w',r',Term.relabel_relabel,targetMap] using witnessRead)

#print axioms exact_OpenPairedFocusErase
#print axioms exact_OpenGuardedChildFrameParts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildProofV1
