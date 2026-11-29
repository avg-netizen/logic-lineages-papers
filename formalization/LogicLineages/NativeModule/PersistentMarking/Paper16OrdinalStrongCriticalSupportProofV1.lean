module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalStrongCriticalSupportTargetsV1

/-! Frozen target SHA-256:
8b1b73f469507349d6a60175fec8d20b4d53202641caf1da5c780abfcd70282b.
The proof uses actual ordinal CNF, finite coefficients, and inverse Veblen
coordinates at epsilon fixed points. No notation evaluation surjectivity is
assumed. -/

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalStrongCriticalSupportProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalStrongCriticalSupportTargetsV1

private abbrev O := Ordinal.{0}

private inductive Generated (G : Set O) : O → Prop
  | zero : Generated G 0
  | generator {a : O} : a ∈ G → Generated G a
  | add {a b : O} : Generated G a → Generated G b → Generated G (a + b)
  | phi {a b : O} : Generated G a → Generated G b → Generated G (veblen a b)

private theorem generatedMono {G H : Set O} (subset : G ⊆ H) {a : O}
    (generated : Generated G a) : Generated H a := by
  induction generated with
  | zero => exact Generated.zero
  | generator member => exact Generated.generator (subset member)
  | add _ _ ih ih' => exact Generated.add ih ih'
  | phi _ _ ih ih' => exact Generated.phi ih ih'

private theorem generatedNatMul {G : Set O} {a : O} (ha : Generated G a) :
    ∀ n : Nat, Generated G (a * n) := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero] using (Generated.zero : Generated G 0)
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using Generated.add ih ha

private theorem allGenerated (a : O) :
    Generated {g | g ∈ Set.range gamma ∧ g ≤ a} a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases zero : a = 0
    · subst a
      exact Generated.zero
    by_cases critical : a ∈ Set.range gamma
    · exact Generated.generator ⟨critical, le_rfl⟩
    have liftChild : ∀ x : O, x < a → Generated {g | g ∈ Set.range gamma ∧ g ≤ a} x := by
      intro x smaller
      apply generatedMono (G := {g | g ∈ Set.range gamma ∧ g ≤ x})
        (H := {g | g ∈ Set.range gamma ∧ g ≤ a}) ?_ (ih x smaller)
      intro g member
      exact ⟨member.1, member.2.trans smaller.le⟩
    by_cases fixed : ω ^ a = a
    · have first : invVeblen₁ a < a := invVeblen₁_lt_iff.mpr ⟨zero, critical⟩
      have second : invVeblen₂ a < a := by simpa only [fixed] using invVeblen₂_lt a
      have generated := Generated.phi (liftChild _ first) (liftChild _ second)
      simpa only [veblen_invVeblen₁_invVeblen₂, fixed] using generated
    · have logSmaller : log ω a < a := by
        apply lt_of_le_of_ne (log_le_self ω a)
        intro equal
        apply fixed
        apply le_antisymm
        · simpa only [equal] using opow_log_le_self ω zero
        · exact right_le_opow a one_lt_omega0
      have each : ∀ p ∈ CNF ω a,
          Generated {g | g ∈ Set.range gamma ∧ g ≤ a} (ω ^ p.1 * p.2) := by
        intro p member
        have exponent := liftChild p.1 ((CNF.fst_le_log member).trans_lt logSmaller)
        have power := Generated.phi (Generated.zero) exponent
        have power' : Generated {g | g ∈ Set.range gamma ∧ g ≤ a} (ω ^ p.1) := by
          simpa only [veblen_zero_apply] using power
        obtain ⟨n, coefficient⟩ := lt_omega0.mp (CNF.snd_lt one_lt_omega0 member)
        rw [coefficient]
        exact generatedNatMul power' n
      have fold : ∀ l : List (O × O),
          (∀ p ∈ l, Generated {g | g ∈ Set.range gamma ∧ g ≤ a} (ω ^ p.1 * p.2)) →
          Generated {g | g ∈ Set.range gamma ∧ g ≤ a}
            (l.foldr (fun p r => ω ^ p.1 * p.2 + r) 0) := by
        intro l
        induction l with
        | nil => intro _; exact Generated.zero
        | cons p tail ih =>
          intro all
          exact Generated.add (all p (by simp))
            (ih (fun q member => all q (by simp only [List.mem_cons]; exact Or.inr member)))
      simpa only [CNF.foldr] using fold (CNF ω a) each

private theorem finiteSupport {G : Set O} {a : O} (generated : Generated G a) :
    ∃ C : Finset O, (∀ g ∈ C, g ∈ G) ∧ Generated (↑C : Set O) a := by
  classical
  induction generated with
  | zero => exact ⟨∅, by simp, Generated.zero⟩
  | @generator a member =>
    exact ⟨{a}, by simpa using member, Generated.generator (by simp)⟩
  | @add a b _ _ ih ih' =>
    obtain ⟨C, hC, generatedC⟩ := ih
    obtain ⟨D, hD, generatedD⟩ := ih'
    refine ⟨C ∪ D, ?_, Generated.add ?_ ?_⟩
    · intro g member
      rcases Finset.mem_union.mp member with member | member
      · exact hC g member
      · exact hD g member
    · exact generatedMono (by intro g member; exact Finset.mem_union.mpr (Or.inl member)) generatedC
    · exact generatedMono (by intro g member; exact Finset.mem_union.mpr (Or.inr member)) generatedD
  | @phi a b _ _ ih ih' =>
    obtain ⟨C, hC, generatedC⟩ := ih
    obtain ⟨D, hD, generatedD⟩ := ih'
    refine ⟨C ∪ D, ?_, Generated.phi ?_ ?_⟩
    · intro g member
      rcases Finset.mem_union.mp member with member | member
      · exact hC g member
      · exact hD g member
    · exact generatedMono (by intro g member; exact Finset.mem_union.mpr (Or.inl member)) generatedC
    · exact generatedMono (by intro g member; exact Finset.mem_union.mpr (Or.inr member)) generatedD

private theorem generatedInClosed {G H : Set O} (zero : 0 ∈ H)
    (add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (phi : ∀ x ∈ H, ∀ y ∈ H, veblen x y ∈ H)
    (included : G ⊆ H) {a : O} (generated : Generated G a) : a ∈ H := by
  induction generated with
  | zero => exact zero
  | generator member => exact included member
  | add _ _ ih ih' => exact add _ ih _ ih'
  | phi _ _ ih ih' => exact phi _ ih _ ih'

theorem exact_FiniteStrongCriticalSupport : FiniteStrongCriticalSupport := by
  intro a
  obtain ⟨C, critical, generated⟩ := finiteSupport (allGenerated a)
  refine ⟨C, critical, ?_⟩
  intro H zero add phi included
  exact generatedInClosed zero add phi (fun g member => included g member) generated

#print axioms exact_FiniteStrongCriticalSupport

end LogicLineages.PersistentMarking.Paper16OrdinalStrongCriticalSupportProofV1
