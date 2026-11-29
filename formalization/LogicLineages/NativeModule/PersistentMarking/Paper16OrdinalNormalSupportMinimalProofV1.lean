module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportMinimalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1

/-! Frozen target SHA-256
349a496459c0130d283effda0b429e2fd04a1cda5de5f57496cf001022c8db5c. -/

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportMinimalProofV1

open Ordinal
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalNormalSupportProofV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalNormalSupportVeblenProofV1
open Paper16OrdinalHullTargetsV1 (hull)
open Paper16OrdinalHullProofV1 (exact_HullClosure exact_HullMinimality)
open Paper16OrdinalNormalSupportMinimalTargetsV1

theorem exact_NormalSupportMinimality : NormalSupportMinimality := by
  classical
  intro a C critical
  constructor
  · intro generating
    let H : Set O := {x | normalSupport x ⊆ C}
    change a ∈ H
    apply generating H
    · change normalSupport 0 ⊆ C
      rw [exact_NormalSupportZero]
      simp
    · intro x hx y hy
      change normalSupport (x + y) ⊆ C
      intro g member
      rcases Finset.mem_union.mp (exact_NormalSupportAddition x y member) with left | right
      · exact hx left
      · exact hy right
    · intro x hx y hy
      change normalSupport (veblen x y) ⊆ C
      intro g member
      rcases Finset.mem_union.mp (exact_NormalSupportVeblen x y member) with left | right
      · exact hx left
      · exact hy right
    · intro g member
      change normalSupport g ⊆ C
      rw [exact_NormalSupportCriticalRoot g (critical g member)]
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact member
  · intro included H zero add phi generators
    apply exact_NormalSupportGeneration a H zero add phi
    intro g member
    exact generators g (included member)

theorem exact_HullNormalSupport : HullNormalSupport := by
  classical
  intro Omega a previous omegaCritical previousCritical x
  let U := hull Omega a previous
  have closed := exact_HullClosure Omega a previous
  have backward : ∀ y : O, (∀ g ∈ normalSupport y, g ∈ U) → y ∈ U := by
    intro y supported
    exact exact_NormalSupportGeneration y U closed.1 closed.2.2.1 closed.2.2.2.1 supported
  let M : Set O := {y | ∀ g ∈ normalSupport y, g ∈ U}
  have zeroM : (0 : O) ∈ M := by
    change ∀ g ∈ normalSupport 0, g ∈ U
    rw [exact_NormalSupportZero]
    simp
  have omegaM : Omega ∈ M := by
    change ∀ g ∈ normalSupport Omega, g ∈ U
    rw [exact_NormalSupportCriticalRoot Omega omegaCritical]
    intro g member
    obtain rfl := Finset.mem_singleton.mp member
    exact closed.2.1
  have addM : ∀ y ∈ M, ∀ z ∈ M, y + z ∈ M := by
    intro y hy z hz g member
    rcases Finset.mem_union.mp (exact_NormalSupportAddition y z member) with left | right
    · exact hy g left
    · exact hz g right
  have phiM : ∀ y ∈ M, ∀ z ∈ M, veblen y z ∈ M := by
    intro y hy z hz g member
    rcases Finset.mem_union.mp (exact_NormalSupportVeblen y z member) with left | right
    · exact hy g left
    · exact hz g right
  have previousM : ∀ b ∈ M, ∀ h : b < a, previous b h ∈ M := by
    intro b member h
    change ∀ g ∈ normalSupport (previous b h), g ∈ U
    rw [exact_NormalSupportCriticalRoot (previous b h) (previousCritical b h)]
    intro g singleton
    obtain rfl := Finset.mem_singleton.mp singleton
    exact closed.2.2.2.2 b (backward b member) h
  have included : U ⊆ M :=
    exact_HullMinimality Omega a previous M ⟨zeroM, omegaM, addM, phiM, previousM⟩
  exact ⟨fun member => included member, backward x⟩

#print axioms exact_NormalSupportMinimality
#print axioms exact_HullNormalSupport

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportMinimalProofV1
