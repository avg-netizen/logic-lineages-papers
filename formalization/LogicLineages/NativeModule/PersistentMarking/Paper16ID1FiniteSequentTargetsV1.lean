module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteSequentTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1SemanticCollapseTargetsV1

def negativeContext {α : Type} (Gamma : List (Formula α)) (v : α → Nat) : Set InfFormula :=
  {p | ∃ phi ∈ Gamma, translate largeStage v phi Fin.elim0 false = p}

def contextSequent {α : Type} (B : Positive (Fin 1)) (Gamma : List (Formula α)) (v : α → Nat) : Set InfFormula :=
  insert (negativeClosure B largeStage) (negativeContext Gamma v)

def finiteSequent {α : Type} (B : Positive (Fin 1)) (Gamma : List (Formula α))
    (phi : Formula α) (v : α → Nat) : Set InfFormula :=
  insert (translate largeStage v phi Fin.elim0 true) (contextSequent B Gamma v)

/-- Remaining strong embedding obligation for the unchanged finite calculus.
It is not asserted by the definitions or by the supporting rule lemmas. -/
def UniformFiniteEmbedding : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Gamma : List (Formula α)) (phi : Formula α),
    Nonempty (Derivation B Gamma phi) → UniformDerivable B (finiteSequent B Gamma phi)

end LogicLineages.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
