module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullCriticalTargetsV1

theorem exact_HullCollapseStrongCritical : HullCollapseStrongCritical := by
  intro Omega a
  let θ := recursiveCollapse Omega a
  let H := hull Omega a (fun b _ => recursiveCollapse Omega b)
  have laws := exact_RecursiveCollapseLaws Omega a
  have closed := exact_HullClosure Omega a (fun b _ => recursiveCollapse Omega b)
  have missing : θ ∉ H := laws.2.2.1
  have initialMember : ∀ x : O, x < θ → x ∈ H := laws.2.2.2
  have principal : IsPrincipal (· + ·) θ := by
    apply isPrincipal_add_iff_add_lt_ne_self.mpr
    intro x hx y hy equal
    apply missing
    rw [← equal]
    exact closed.2.2.1 x (initialMember x hx) y (initialMember y hy)
  obtain zero | ⟨x, power⟩ := isPrincipal_add_iff_zero_or_omega0_opow.mp principal
  · exact False.elim (laws.1.ne' zero)
  have exponentLe : x ≤ θ := power ▸ right_le_opow x one_lt_omega0
  have exponentEqual : x = θ := by
    apply le_antisymm exponentLe
    by_contra notLe
    have smaller : x < θ := lt_of_not_ge notLe
    apply missing
    have value := closed.2.2.2.1 0 closed.1 x (initialMember x smaller)
    simpa only [veblen_zero_apply, power] using value
  have fixed : ω ^ θ = θ := by simpa only [exponentEqual] using power
  by_contra notCritical
  have first : invVeblen₁ θ < θ := invVeblen₁_lt_iff.mpr ⟨laws.1.ne', notCritical⟩
  have second : invVeblen₂ θ < θ := by simpa only [fixed] using invVeblen₂_lt θ
  apply missing
  have value := closed.2.2.2.1 _ (initialMember _ first) _ (initialMember _ second)
  simpa only [veblen_invVeblen₁_invVeblen₂, fixed] using value

#print axioms exact_HullCollapseStrongCritical

end LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalProofV1
