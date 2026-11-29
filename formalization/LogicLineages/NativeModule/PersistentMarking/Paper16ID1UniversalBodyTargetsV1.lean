module

public import LogicLineages.NativeModule.PersistentMarking.ExternalOrdinalInterfaceID1Targets
public import LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperatorsSupportProof

/-! Exact universal-child view of the existing positive-body grammar.
Arithmetic truth stays in the predicate-free domain/guard; every recursive
dependency is an actual body predicate occurrence. No derivation rule changes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniversalBodyTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators OrdinaryArithmetic
open NumberedWindowExternalIDStages ExternalOrdinalInterfaceID1Targets

def positiveDomain : {α : Type} → Positive α → (α → Nat) → Prop
  | _, .arithmetic phi, v => phi.Realize v
  | _, .predicate _, _ => True
  | _, .conj p q, v => positiveDomain p v ∧ positiveDomain q v
  | _, .guarded g p, v => g.Realize v → positiveDomain p v
  | _, .all p, v => ∀ xs : Fin 1 → Nat, positiveDomain p (Sum.elim v xs)

def positiveChild : {α : Type} → Positive α → (α → Nat) → Nat → Prop
  | _, .arithmetic _, _, _ => False
  | _, .predicate t, v, n => t.realize v = n
  | _, .conj p q, v, n => positiveChild p v n ∨ positiveChild q v n
  | _, .guarded g p, v, n => g.Realize v ∧ positiveChild p v n
  | _, .all p, v, n => ∃ xs : Fin 1 → Nat, positiveChild p (Sum.elim v xs) n

def bodyDomain (B : Positive (Fin 1)) (n : Nat) : Prop := positiveDomain B ![n]

def bodyChild (B : Positive (Fin 1)) (n m : Nat) : Prop := positiveChild B ![n] m

def PositiveUniversalView : Prop :=
  ∀ (α : Type) (B : Positive α) (P : Nat → Prop) (v : α → Nat),
    PositiveArithmeticOperators.realize P B.formula v ↔
      positiveDomain B v ∧ ∀ n, positiveChild B v n → P n

def BodyStageUniversalView : Prop :=
  ∀ (B : Positive (Fin 1)) (a : Ordinal.{0}) (n : Nat),
    stage (· < ·) Ordinal.lt_wf (bodyOperator B) a n ↔
      bodyDomain B n ∧ ∀ m, bodyChild B n m →
        ∃ b : Ordinal.{0}, b < a ∧ stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m

end LogicLineages.PersistentMarking.Paper16ID1UniversalBodyTargetsV1
