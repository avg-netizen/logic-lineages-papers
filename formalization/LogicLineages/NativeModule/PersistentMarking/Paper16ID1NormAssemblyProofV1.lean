module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NormAssemblyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledCutEliminationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ProofHeightBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1NormAssemblyProofV1

open Paper16ID1NormAssemblyTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1BoundedSoundnessTargetsV1
open Paper16ID1SemanticCollapseProofV1 Paper16ID1ControlledCutEliminationProofV1
open Paper16ID1ProofHeightBoundProofV1 Paper16ID1CollapseContextProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledArithmeticProofV1
open Paper16ID1InitialControlProofV1 Paper16ID1SourceCollapseOrderProofV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersOperatorProofV1 Paper16PohlersHullTargetsV1
open Ordinal
open scoped Ordinal

theorem exact_NormFromFiniteEmbedding : NormFromFiniteEmbedding := by
  intro embedding B n finiteProof
  obtain ⟨k, beta, below, derived⟩ := embedding B n finiteProof
  let Omega : Ordinal.{0} := Ordinal.omega 1
  let endpoint : Ordinal.{0} := epsilon (Omega + 1)
  let height := Paper16ID1PartialCutEliminationTargetsV1.exponentialHeight beta k
  let Gamma : Set InfFormula := {InfFormula.member Omega n true}
  have eliminated := exact_SourceFiniteCutElimination Omega 0 B Omega k beta _ derived
  have heightBelow : height < endpoint := exact_CutHeightsBelowEpsilon (Omega + 1) beta below k
  have fragment : FragmentSequent Omega Gamma := by
    intro p member
    have equal : p = InfFormula.member Omega n true := member
    subst p
    exact le_rfl
  have closed : ClosedSequent (sourceOperator Omega 0) Gamma := by
    rintro a ⟨p, member, contains⟩
    have equal : p = InfFormula.member Omega n true := member
    subst p
    have equal : a = Omega := contains
    subst a
    exact (exact_SourceInitialControl 0).omegaMember
  have fullClosed : ClosedSequent (sourceOperator Omega 0) (insert (negativeClosure B Omega) Gamma) := by
    rw [ClosedSequent, sequent_parameters_insert]
    exact Set.union_subset (closure_closed B 0) closed
  have heightMember : height ∈ sourceOperator Omega 0 ∅ := closed_height fullClosed eliminated
  have indexMember : ω ^ height ∈ sourceOperator Omega 0 ∅ :=
    (exact_SourceOperatorArithmetic Omega 0).omegaPower ∅ height heightMember
  have liftedMember : ω ^ height ∈ sourceOperator Omega endpoint ∅ :=
    exact_SourceOperatorIndexMonotone Omega ∅ zero_le indexMember
  have indexBelow : ω ^ height < endpoint := by
    have result := (opow_lt_opow_iff_right one_lt_omega0).mpr heightBelow
    simpa only [endpoint, omega0_opow_epsilon] using result
  have collapseBelow : sourceCollapse Omega (ω ^ height) < bachmannHoward :=
    exact_SourceCollapseBelowBH _ indexBelow liftedMember
  have capped := exact_RelativeSemanticCollapse B 0 height Gamma
    (exact_SourceInitialControl 0).zeroMember fragment closed eliminated
  obtain ⟨p, member, present⟩ := capped
  have equal : p = InfFormula.member Omega n true := member
  subst p
  have smallStage : belowStage B (sourceCollapse Omega (ω ^ height)) n := by
    simpa only [cappedTruth, Omega, if_pos rfl, if_true, zero_add] using present
  obtain ⟨a, aBelow, staged⟩ := smallStage
  exact ⟨a, aBelow.trans collapseBelow, staged⟩

#print axioms exact_NormFromFiniteEmbedding

end LogicLineages.PersistentMarking.Paper16ID1NormAssemblyProofV1
