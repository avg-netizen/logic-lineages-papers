module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsFrontLeaf nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenProofV1 (exact_FAbsOpenLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem typedAtBody (V : Program 1) (q w r f d c l bs es : OTerm α)
    (shell : D B Γ (eqn r (fAbsLambdaTerm f d c l bs es)))
    (check : D B Γ (bit (fAbsBodyTyped V) ![q,w,r])) :
    D B Γ (unary V (suc z) (numberedTerm f c l bs es)) := by
  let body := numberedTerm f c l bs es
  let binder := fAbsLambdaTerm f d c l bs es
  let tape : Fin 3 → OTerm α := ![q,w,r]
  have tag : D B Γ (unary (literal 1 2) (numeral 2) binder) := literalGraph 2 ![binder]
  have exactBody := (packedNode (literal 1 2) (numeral 2) [d,body] tag).2.2.1
  have term : D B Γ (unary (field 1) body r) :=
    headTransport (field 1) body binder r Fin.elim0 (shell.map symm) exactBody
  have read : D B Γ (programGraph (frameSlot 1 2) body tape) := onTape (field 1) 2 body tape term
  apply compositionRecover V ![frameSlot 1 2] (suc z) tape ![body] check
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

theorem exact_FAbsClosedFrontOpen : FAbsClosedFrontOpen := by
  intro V leaves B α Γ q w r goal held use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  simp only [fAbsClosedFrontLeaf,if_pos rfl] at held
  obtain ⟨front⟩ := conjunctionRecover (fAbsFrontLeaf leaves 5)
    (conjunction (nonzeroBit fAbsSourceExtras) (fAbsBodyTyped V)) xs held
  obtain ⟨checked⟩ := conjunctionRecover (nonzeroBit fAbsSourceExtras) (fAbsBodyTyped V) xs
    ⟨Derivation.conjunctionRight front⟩
  have literalRun : D B Γ (bit (fAbsFrontLeaf leaves 5) xs) := ⟨Derivation.conjunctionLeft front⟩
  have guard : D B Γ (bit (nonzeroBit fAbsSourceExtras) xs) := ⟨Derivation.conjunctionLeft checked⟩
  have typedBody : D B Γ (bit (fAbsBodyTyped V) xs) := ⟨Derivation.conjunctionRight checked⟩
  apply optionGraphCases fAbsSourceExtras xs goal
  · intro β j Δ keep missing
    let tape : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
    have selected := renameInto guard j Δ keep
    simp only [bit,programRename,xs,tripleInputsRename,sucRelabel,zRelabel] at selected
    simp only [xs,tripleInputsRename] at missing
    have empty := zeroBranchElim fAbsSourceExtras (constantZero 3) (literal 3 1) (suc z) tape missing selected
    obtain ⟨eq⟩ := valueUnique (constantZero 3) (suc z) z tape empty (constantZeroValue tape)
    exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩
  · intro β j Δ old keep parsed
    have kept := renameInto literalRun j Δ keep
    simp only [bit,programRename,xs,tripleInputsRename,sucRelabel,zRelabel] at kept
    simp only [xs,tripleInputsRename] at parsed
    apply exact_FAbsOpenLeaf leaves B β Δ (q.relabel j) (w.relabel j) (r.relabel j) (goal.relabel j) kept
    intro γ k Θ f d c l bs es stay p literal
    let m := k ∘ j
    have scope (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Θ := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
    have source := renameInto parsed k Θ stay
    simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at source
    have body := renameInto typedBody m Θ scope
    simp only [bit,programRename,xs,tripleInputsRename,sucRelabel,zRelabel] at body
    have typed := typedAtBody V (q.relabel m) (w.relabel m) (r.relabel m) f d c l bs es
      (by simpa only [m,Term.relabel_relabel] using literal.lambda) body
    rw [formulaRelabelComposition]
    exact use γ m Θ f d c l bs es (old.relabel k) scope
      (by simpa only [m,bit,Term.relabel_relabel] using p)
      (by simpa only [m,Term.relabel_relabel] using literal)
      source typed

#print axioms exact_FAbsClosedFrontOpen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1
