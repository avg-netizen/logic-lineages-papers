module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniversalBodyTargetsV1

/-! Signed infinitary formulas for the actual single positive inductive body.
The stage atom denotes the union of strictly earlier existing stages, as in
Pohlers9.3. Arithmetic leaves are Boolean literals; quantified arithmetic is
to be translated through the logical constructors, not made an initial axiom.
This syntax supplies no derivability or ordinal-bound assumption. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryFormulaTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open NumberedWindowExternalIDStages ExternalOrdinalInterfaceID1Targets
open Ordinal
open scoped Ordinal

def belowStage (B : Positive (Fin 1)) (a : Ordinal.{0}) (n : Nat) : Prop :=
  ∃ b : Ordinal.{0}, b < a ∧ stage (· < ·) Ordinal.lt_wf (bodyOperator B) b n

inductive InfFormula : Type 1 where
  | literal (value : Bool)
  | member (a : Ordinal.{0}) (n : Nat) (positive : Bool)
  | conjunction (left right : InfFormula)
  | disjunction (left right : InfFormula)
  | universal (children : Nat → InfFormula)
  | existential (children : Nat → InfFormula)

def dual : InfFormula → InfFormula
  | .literal b => .literal (!b)
  | .member a n p => .member a n (!p)
  | .conjunction p q => .disjunction (dual p) (dual q)
  | .disjunction p q => .conjunction (dual p) (dual q)
  | .universal f => .existential (fun n => dual (f n))
  | .existential f => .universal (fun n => dual (f n))

def truth (B : Positive (Fin 1)) : InfFormula → Prop
  | .literal b => b = true
  | .member a n positive => if positive then belowStage B a n else ¬ belowStage B a n
  | .conjunction p q => truth B p ∧ truth B q
  | .disjunction p q => truth B p ∨ truth B q
  | .universal f => ∀ n, truth B (f n)
  | .existential f => ∃ n, truth B (f n)

noncomputable def rank : InfFormula → Ordinal.{0}
  | .literal _ => 0
  | .member a _ _ => ω * a
  | .conjunction p q => max (rank p) (rank q) + 1
  | .disjunction p q => max (rank p) (rank q) + 1
  | .universal f => (⨆ n, rank (f n)) + 1
  | .existential f => (⨆ n, rank (f n)) + 1

def DualInvolution : Prop := ∀ p, dual (dual p) = p

def DualTruth : Prop := ∀ (B : Positive (Fin 1)) (p : InfFormula),
  truth B (dual p) ↔ ¬ truth B p

def DualRank : Prop := ∀ p, rank (dual p) = rank p

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryFormulaTargetsV1
