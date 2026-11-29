module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseIndexProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1KeptInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CappedMonotonicProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveFragmentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedFragmentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1CriticalClosureProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1BoundedTruthTargetsV1
open Paper16ID1BoundedSoundnessTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1CollapseStepTargetsV2 Paper16ID1CollapseIndexTargetsV1
open Paper16ID1CollapseContextProofV1 Paper16ID1CollapseIndexProofV1
open Paper16ID1KeptInversionProofV1 Paper16ID1CappedMonotonicProofV1
open Paper16ID1SourceCollapseOrderProofV1 Paper16ID1PositiveFragmentProofV1
open Paper16ID1BoundedLogicalProofV1 Paper16ID1BoundedFragmentProofV1
open Paper16ID1BoundedSoundnessProofV1 Paper16ID1ControlledBaseProofV1
open Paper16ID1InitialControlProofV1 Paper16ID1InfinitaryDecompositionProofV1
open Paper16PohlersOperatorProofV1

theorem body_closed_at (B : Positive (Fin 1)) (g a : Ordinal.{0}) (n : Nat) (positive : Bool)
    (member : a ∈ H g ∅) : parameters (translate a ![n] B.formula Fin.elim0 positive) ⊆ H g ∅ :=
  (signed_body_parameters B a n positive).trans (by
    intro x hx
    have equal : x = a := hx
    subst x
    exact member)

theorem exact_CriticalClosureStep : CriticalClosureStep := by
  classical
  intro B beta b0 below ih g Gamma n hg fragment closed premise
  by_contra absent
  have laws := exact_SourceOperatorSkolem Omega g
  have omegaMem := (exact_SourceInitialControl g).omegaMember
  have pairParams := pair_closed B g n
  have fullClosed := insert_closed (insert_closed closed (closure_closed B g)) pairParams
  have b0Mem : b0 ∈ H g ∅ := closed_height fullClosed premise
  have indexStep := exact_CollapseIndexStep g beta b0 below
  have capBelow : cap g b0 ≤ cap g beta := exact_SourceCollapseMonotone indexStep.1.le
  have bodyFragment := exact_PositiveBodyFragment (Fin 1) B Omega Omega ![n] le_rfl
  have bodyParams := body_closed_at B g Omega n true omegaMem
  have firstComponent := kept_inversion laws (closurePair B n) rfl ⟨true⟩ pairParams premise
  have firstProof : ControlledDerivation B (H g) Omega b0
      (insert (negativeClosure B Omega) (insert (translate Omega ![n] B.formula Fin.elim0 true) Gamma)) :=
    swap_closure firstComponent
  have first := ih g _ hg (insert_fragment fragment bodyFragment) (insert_closed closed bodyParams) firstProof
  have firstTruth : cappedTruth B Omega (cap g b0) (translate Omega ![n] B.formula Fin.elim0 true) :=
    capped_choice_from_absent fragment capBelow absent first
  have bodyAt : truth B (translate (cap g b0) ![n] B.formula Fin.elim0 true) := by
    have converted := (capped_translation B Omega (cap g b0) B.formula Omega ![n] Fin.elim0 true).mp firstTruth
    simpa only [if_pos rfl, if_true] using converted
  have staged := (stage_iff_body B (cap g b0) n).mpr bodyAt
  have thetaSmall : cap g b0 < Omega := exact_SourceCollapseCountable _
  let nextIndex := extendedIndex g b0
  have controls := exact_ExtendedIndexControl g b0 hg b0Mem
  have secondComponent : ControlledDerivation B (H g) Omega b0
      (insert (InfFormula.member Omega n false) (insert (negativeClosure B Omega) Gamma)) :=
    kept_inversion laws (closurePair B n) rfl ⟨false⟩ pairParams premise
  have atomParams : parameters (.member Omega n false) ⊆ H g ∅ := by
    intro a ha
    have equal : a = Omega := ha
    subst a
    exact omegaMem
  have inverted := kept_inversion laws (.member Omega n false) rfl ⟨cap g b0, thetaSmall⟩ atomParams secondComponent
  have enlarged := source_operator_enlarge (source_le_extended g b0) inverted
  have secondProof : ControlledDerivation B (H nextIndex) Omega b0
      (insert (negativeClosure B Omega) (insert (translate (cap g b0) ![n] B.formula Fin.elim0 false) Gamma)) :=
    swap_closure enlarged
  have closedNext : ClosedSequent (H nextIndex) Gamma := by
    intro a ha
    exact exact_SourceOperatorIndexMonotone Omega ∅ (source_le_extended g b0) (closed ha)
  have negativeFragment := translation_fragment_small B.formula Omega (cap g b0) thetaSmall ![n] Fin.elim0 false
  have negativeParams := body_closed_at B nextIndex (cap g b0) n false controls.2
  have second := ih nextIndex _ controls.1 (insert_fragment fragment negativeFragment)
    (insert_closed closedNext negativeParams) secondProof
  have capNextBelow : cap nextIndex b0 ≤ cap g beta := exact_SourceCollapseMonotone indexStep.2.le
  have negativeTruth : cappedTruth B Omega (cap nextIndex b0) (translate (cap g b0) ![n] B.formula Fin.elim0 false) :=
    capped_choice_from_absent fragment capNextBelow absent second
  exact (capped_body_iff B Omega (cap nextIndex b0) (cap g b0) n false thetaSmall).mp negativeTruth staged

#print axioms exact_CriticalClosureStep

end LogicLineages.PersistentMarking.Paper16ID1CriticalClosureProofV1
