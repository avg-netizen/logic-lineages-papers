module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDescendingTickSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootCallPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRunTerminalFlagProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Constructor dispatch proof. Target SHA-256
b391206154a74f5f507464430e5941db9e164699cf8e3661273def4cd411acbd. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (rootCall)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (exact_OpenLiteralAtomicNoFunctionFrame)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf literalBetaLeaf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (exact_OpenLiteralBetaCalls)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt exact_OpenPhysicalFirstTickCases)
open NumberedWindowInternalLiteralDescendingTickSupportProof (tickFrameCases tickFrame)
open NumberedWindowInternalLiteralRunTerminalFlagProof (exact_OpenTerminalFirstTickFlag)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit exact_OpenLiteralRootCaseElimination)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root shapes)
open NumberedWindowInternalLiteralRootCallPayloadProof (exact_OpenLiteralRootCallPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsRootTargetsV1
open Paper16AccessibilityMilestoneHeadRawStepProofV2 (atomicRootUnderlying)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontOpenProofV2 (exact_OpenHeadFrontLeafBottom)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem constructorNonAux (head : Nat) (which : head = 4 ∨ head = 5) (q : OTerm α)
    (held : D B Γ (unary cellHead (numeral head) q)) :
    D B Γ (unary termShape z q) := by
  have ne : head ≠ 6 := by rcases which with rfl | rfl <;> decide
  exact headerReject head 6 4 ne q held

theorem exact_ConstructorRootCases : ConstructorRootCases := by
  intro Vb U leaves head which B α Γ q w r goal P headAt held use bottom
  apply exact_OpenLiteralRootCallPayload P ![q,w,r] goal held
  intro β j Δ payload keep read accepted
  rw [tripleInputsRename] at read
  let ys : Fin 3 → OTerm β := ![q.relabel j,payload,r.relabel j]
  let L := withBetaLeaf Vb U (headFrontLeaf leaves)
  have routed : D B Δ (bit (root (leafAtAuxiliary L)) ys) :=
    atomicRootUnderlying _ ys accepted
  have headAt' := renameInto headAt j Δ keep
  rw [unaryRename,numeralRename] at headAt'
  have nonAux : D B Δ (programGraph sourceIsAux z ys) :=
    onTape termShape 0 z ys (constructorNonAux head which (q.relabel j) headAt')
  apply exact_OpenLiteralRootCaseElimination (leafAtAuxiliary L) ys (goal.relabel j) routed
  intro tag arity valid Ω stay envelope selected
  have narrow : tag < 6 ∨ tag = 6 ∨ tag = 7 := by
    have cases' := valid
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cases'
    rcases cases' with h | h | h | h | h | h | h | h <;> omega
  have nonAux' := nonAux.map (Derivation.weakening stay)
  have keep' (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Ω := stay _ (keep f hf)
  rcases narrow with low | six | seven
  · have selected' := selected
    simp only [leafAtAuxiliary,if_pos low] at selected'
    have leaf := zeroBranchElim sourceIsAux (L tag) (constantZero 3)
      (suc z) ys nonAux' selected'
    have ne : tag ≠ 6 := by omega
    exact use tag arity valid low β j Ω payload keep'
      (read.map (Derivation.weakening stay)) envelope
      (by simpa only [L,withBetaLeaf,if_neg ne] using leaf)
  · subst tag
    have leaf := zeroBranchElim sourceIsAux (L 6) (conjunction (L 6) functionLambdaHeader)
      (suc z) ys nonAux' selected
    obtain ⟨pair⟩ := conjunctionRecover _ (literalBetaLeaf Vb U) ys leaf
    have calls := exact_OpenLiteralBetaCalls Vb U (q.relabel j) payload (r.relabel j)
      ⟨Derivation.conjunctionRight pair⟩
    obtain ⟨bad⟩ := valueUnique sourceIsAux (suc z) z ys calls.source nonAux'
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · subst tag
    have leaf := zeroBranchElim sourceIsAux (L 7) (conjunction (L 7) targetBottom)
      (suc z) ys nonAux' selected
    have hit := (exact_OpenHeadFrontLeafBottom leaves B β Ω ys leaf).2
    have shaped : D B Ω (unary (nodeGood (literal 1 3) 1) (suc z) (r.relabel j)) := by
      apply compositionRecover (nodeGood (literal 1 3) 1) (fun _ : Fin 1 => .projection 2)
        (suc z) ys ![r.relabel j] hit
      intro i
      obtain rfl := Fin.eq_zero i
      exact projectionValue 2 ys
    exact bottom β j Ω keep' shaped

private theorem rejectZeroFrame (P F : Program 3) (q w r : OTerm α)
    (tick : D B Γ (TickAt P F z z q w r)) (held : D B Γ (bit (ownRun P F) ![q,w,r])) :
    D B Γ (⊥ : Formula α) := by
  obtain ⟨bad⟩ := exact_OpenTerminalFirstTickFlag P F q w r z tick held
  exact ⟨sucNeZeroApply (symm bad)⟩

theorem exact_ConstructorOwnCases : ConstructorOwnCases := by
  intro P F head which B α Γ q w r goal source held rootCase contextCase
  apply exact_OpenPhysicalFirstTickCases P F q w r goal
  · intro β j Δ frame keep _ call tick
    let q' := q.relabel j
    let w' := w.relabel j
    let r' := r.relabel j
    have source' := renameInto source j Δ keep
    rw [unaryRename,numeralRename] at source'
    have zero := exact_OpenLiteralAtomicNoFunctionFrame q' w' r'
      (constructorNonAux head which q' source')
    have equal := valueUnique chosenFrame frame z ![q',w',r'] call zero
    have off := tickFrame P F z frame z q' w' r' tick equal
    exact (rejectZeroFrame P F q' w' r' off
      (moveBit (ownRun P F) q w r j Δ keep held)).map Derivation.explosion
  · intro β j Δ flag keep good call tick
    have unit := exact_OpenTerminalFirstTickFlag P F (q.relabel j) (w.relabel j) (r.relabel j)
      flag tick (moveBit (ownRun P F) q w r j Δ keep held)
    exact rootCase β j Δ keep good
      (outputTransport (rootCall P) flag (suc z) ![q.relabel j,w.relabel j,r.relabel j] unit call)
  · intro β j Δ frame keep call tick
    let q' := q.relabel j
    let w' := w.relabel j
    let r' := r.relabel j
    have earlier := moveBit (ownRun P F) q w r j Δ keep held
    apply tickFrameCases P F q' w' r' frame (goal.relabel j) tick
    · intro Ω stay off
      exact (rejectZeroFrame P F q' w' r' off
        (earlier.map (Derivation.weakening stay))).map Derivation.explosion
    · intro γ k Ω n stay eq live
      have call' := renameInto call k Ω stay
      rw [programRename,tripleInputsRename] at call'
      have hit := outputTransport F (frame.relabel k) (suc n) ![q'.relabel k,w'.relabel k,r'.relabel k] eq call'
      have done := moveBit (ownRun P F) q' w' r' k Ω stay earlier
      let m := k ∘ j
      have keep' (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ω := by
        simpa only [m,formulaRelabelComposition] using stay _ (keep f hf)
      have reply := contextCase γ m Ω n keep'
        (by simpa only [m,q',w',r',Term.relabel_relabel] using hit)
        (by simpa only [m,q',w',r',Term.relabel_relabel] using live)
        (by simpa only [m,q',w',r',Term.relabel_relabel] using done)
      simpa only [m,formulaRelabelComposition] using reply

#print axioms exact_ConstructorRootCases
#print axioms exact_ConstructorOwnCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1
