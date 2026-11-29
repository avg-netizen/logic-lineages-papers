module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationResultStackCompositionFrameConstructorsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationFixedPointProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The two original prefix recursor cases preserve the actual tail relation.
Frozen target SHA-256 `72f8eb71b90c92c75745afc326daa6f2ba2fd46ead1c7cad803764aea4082aca`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalApplicationResultStackCompositionFrameConstructorsProof (conjunctionRejectLeft)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationProof (frontSuccForward)
open ID1Completion.InternalNumericIterationFixedPointProof (fixedValue)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatRename)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1
  (prefixMatchTest prefixDropPair prefixStep prefixState)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
  (exact_PrefixStepPush readPrefixState)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1 (exact_PrefixContextRows)
open Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1 (exact_PrefixMatchCases prefixConsCongr)
open Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

theorem exact_PositivePrefixGuard (R : Program 2) :
    PositivePrefixRelation (conjunction (callOne cellGood (.projection 1)) R) := by
  intro B α Γ input state held
  let tape : Fin 2 → OTerm α := ![input,state]
  obtain ⟨both⟩ := conjunctionRecover (callOne cellGood (.projection 1)) R tape held
  apply compositionRecover cellGood (fun _ : Fin 1 => .projection 1)
    (suc z) tape ![state] ⟨.conjunctionLeft both⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 tape

theorem exact_PrefixContextZero : PrefixContextZero := by
  intro R B α Γ input src dst ok
  let state := rawCons src dst
  have report := (readPrefixState (B := B) (Γ := Γ) input z src dst state).mpr (repeatZeroValue prefixStep state)
  exact (exact_PrefixContextRows R B α Γ input z src dst state report).mp ok

private theorem prefixZero : G B Γ prefixStep z ![z] := by
  have failed : G B Γ prefixMatchTest z ![z] :=
    conjunctionRejectLeft cellGood _ ![z] nilReject
  exact zeroBranchIntro prefixMatchTest (constantZero 1) prefixDropPair z ![z] failed
    (zeroConstantValue ![z])

private theorem zeroTest (pair : OTerm α) (bad : D B Γ (programGraph prefixMatchTest (suc z) ![pair]).not) :
    G B Γ prefixStep z ![pair] :=
  zeroBranchIntro prefixMatchTest (constantZero 1) prefixDropPair z ![pair]
    (conjunctionReject cellGood _ ![pair] bad) (zeroConstantValue ![pair])

private theorem impossible (pair depth state : OTerm α) (goal : Formula α)
    (failed : G B Γ prefixStep z ![pair])
    (row : D B Γ (repeatGraph prefixStep state (suc depth) pair))
    (good : G B Γ cellGood (suc z) ![state]) : D B Γ goal := by
  have residual := frontSuccForward prefixStep depth state pair z failed row
  have fixed := fixedValue prefixStep depth z (prefixZero (B := B) (Γ := Γ))
  have same := valueUnique (repeatProgram prefixStep) state z ![depth,z] residual fixed
  have one : G B Γ cellGood (suc z) ![z] := by
    apply inputsTransport cellGood (suc z) ![state] ![z] _ good
    intro i
    obtain rfl := Fin.eq_zero i
    exact same
  obtain ⟨bad⟩ := valueUnique cellGood (suc z) z ![(z : OTerm α)] one nilReject
  exact ⟨.explosion (sucNeZeroApply bad)⟩

theorem exact_PrefixContextSucc : PrefixContextSucc := by
  intro R positive B α Γ input depth src dst goal original use
  apply programCases prefixState ![input,suc depth,src,dst] goal
  intro β j Δ state keep read
  simp only [quadInputsRename,sucRelabel] at read
  let a := input.relabel j
  let d := depth.relabel j
  let source := src.relabel j
  let target := dst.relabel j
  let pair := rawCons source target
  have ran := (readPrefixState a (suc d) source target state).mp read
  have acceptance := renameInto original j Δ keep
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at acceptance
  have held := (exact_PrefixContextRows R B β Δ a (suc d) source target state read).mp acceptance
  let bit := programGraph prefixMatchTest (suc z) ![pair]
  apply formulaCases bit (goal.relabel j)
  · let Δ₁ := bit :: Δ
    have hit : G B Δ₁ prefixMatchTest (suc z) ![pair] := ⟨.hypothesis List.mem_cons_self⟩
    apply exact_PrefixMatchCases B β Δ₁ source target (goal.relabel j) hit
    intro γ k Ξ dom s t stay sameS sameT
    let m := k ∘ j
    let e := a.relabel k
    let n := d.relabel k
    let p := rawCons (source.relabel k) (target.relabel k)
    let next := rawCons s t
    let pushed := rawCons (rawCons dom s) (rawCons dom t)
    have carry (f : Formula β) (hf : f ∈ Δ) : f.relabel k ∈ Ξ :=
      stay f (List.mem_cons_of_mem _ hf)
    have retains (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
      rw [← formulaRelabelComposition]
      exact carry (f.relabel j) (keep f hf)
    have old := renameInto ran k Ξ carry
    simp only [repeatRename,sucRelabel,pair,rawConsRename] at old
    have exactTape := prefixConsCongr (source.relabel k) (target.relabel k) _ _ sameS sameT
    have step : G B Ξ prefixStep next ![p] := by
      apply inputsTransport prefixStep next ![pushed] ![p] _ (exact_PrefixStepPush B γ Ξ dom s t)
      intro i
      obtain rfl := Fin.eq_zero i
      exact exactTape.map symm
    have tail := frontSuccForward prefixStep n (state.relabel k) p next step old
    have current := (readPrefixState e n s t (state.relabel k)).mpr tail
    have h := renameInto held k Ξ carry
    simp only [programRename,NumberedWindowInternalSparseFieldParserOpenSyntaxProof.binaryInputsRename,
      sucRelabel,zRelabel] at h
    have reduced := (exact_PrefixContextRows R B γ Ξ e n s t (state.relabel k) current).mpr h
    rw [formulaRelabelComposition]
    exact use γ m Ξ dom s t retains
      (by simpa only [source,m,Term.relabel_relabel] using sameS)
      (by simpa only [target,m,Term.relabel_relabel] using sameT)
      (by simpa only [e,n,a,d,m,Term.relabel_relabel] using reduced)
  · have no : D B (bit.not :: Δ) bit.not := ⟨.hypothesis List.mem_cons_self⟩
    exact impossible pair d state (goal.relabel j) (zeroTest pair no) (withHyp ran bit.not)
      (withHyp (positive B β Δ a state held) bit.not)

#print axioms exact_PositivePrefixGuard
#print axioms exact_PrefixContextZero
#print axioms exact_PrefixContextSucc

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesProofV1
