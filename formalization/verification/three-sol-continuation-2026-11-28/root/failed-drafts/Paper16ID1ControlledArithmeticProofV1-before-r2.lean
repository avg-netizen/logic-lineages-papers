module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledArithmeticProofV1

open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16PohlersOperatorTargetsV1 Paper16PohlersOperatorProofV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalNormalSupportVeblenProofV1
open Ordinal
open scoped Ordinal

theorem exact_SourceOperatorArithmetic : SourceOperatorArithmetic := by
  intro Omega a
  have closed (X : Set Ordinal.{0}) :=
    (exact_SeededSourceClosure Omega a (fun b _ => Paper16PohlersHullTargetsV1.sourceCollapse Omega b) X).1
  refine ⟨fun X => (closed X).1, ?_, ?_⟩
  · intro X x hx y hy
    apply ((closed X).2.2.1 (x + y)).mpr
    intro g hg
    rcases Finset.mem_union.mp (exact_NormalSupportAddition x y hg) with left | right
    · exact ((closed X).2.2.1 x).mp hx g left
    · exact ((closed X).2.2.1 y).mp hy g right
  · intro X x hx
    change veblen 0 x ∈ sourceOperator Omega a X
    apply ((closed X).2.2.1 (veblen 0 x)).mpr
    intro g hg
    rcases Finset.mem_union.mp (exact_NormalSupportVeblen 0 x hg) with left | right
    · exact ((closed X).2.2.1 0).mp (closed X).1 g left
    · exact ((closed X).2.2.1 x).mp hx g right

theorem extend_arithmetic {H : OrdinalOperator} (laws : ArithmeticHullLaws H) (X : Set Ordinal.{0}) :
    ArithmeticHullLaws (extend H X) :=
  ⟨fun Y => laws.zero (X ∪ Y), fun Y a ha b hb => laws.add (X ∪ Y) a ha b hb,
    fun Y a ha => laws.omegaPower (X ∪ Y) a ha⟩

#print axioms exact_SourceOperatorArithmetic
#print axioms extend_arithmetic

end LogicLineages.PersistentMarking.Paper16ID1ControlledArithmeticProofV1
