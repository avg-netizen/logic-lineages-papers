module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InitialControlProofV1

open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1InitialControlTargetsV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersOperatorProofV1

theorem exact_SourceInitialControl : SourceInitialControl := by
  intro a
  have closed := (exact_SeededSourceClosure (Ordinal.omega 1) a
    (fun b _ => Paper16PohlersHullTargetsV1.sourceCollapse (Ordinal.omega 1) b) ∅).1
  refine ⟨Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one, closed.1, closed.2.1, ?_⟩
  intro b below
  have same := Set.ext_iff.mp (exact_SourceOperatorTransitive a) b
  simpa only [Set.mem_inter_iff, Set.mem_Iio, below, and_true] using same

theorem theta_positive {H Omega theta} (control : InitialHullControl H Omega theta) : 0 < theta :=
  (control.initial 0 control.omegaPositive).mp control.zeroMember

theorem absorb_closed_parameters {H : OrdinalOperator} (laws : SkolemLaws H)
    (X : Set Ordinal.{0}) (closed : X ⊆ H ∅) : H X ⊆ H ∅ :=
  laws.absorption ∅ X closed

#print axioms exact_SourceInitialControl
#print axioms theta_positive

end LogicLineages.PersistentMarking.Paper16ID1InitialControlProofV1
