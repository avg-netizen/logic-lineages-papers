module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOptionApplicationV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowComputabilityFormulaTargets (formula)
open Paper16AccessibilityMilestoneOptionApplicationV2 (candidateAddress)

def selectApply (L : Program 3) (fn arg : Program 5) : Program 5 :=
  .composition (candidateAddress L) ![fn,arg]

def checkSelectApply (i : Program 1) (L : Program 3) (fn arg : Program 5) : Program 5 :=
  .composition (applicationGuard i L) ![fn,arg,selectApply L fn arg]

def selectResult (L : Program 3) (fn : Program 5) : List (Ty × Program 5) → Program 5
  | [] => fn
  | (_,arg) :: rest => selectResult L (selectApply L fn arg) rest

def selectRun (i : Program 1) (L : Program 3) (fn : Program 5) : List (Ty × Program 5) → Program 5
  | [] => constantOne 5
  | (_,arg) :: rest => conjunction (checkSelectApply i L fn arg) (selectRun i L (selectApply L fn arg) rest)

def selectArrow (result : Ty) : List (Ty × Program 5) → Ty
  | [] => result
  | (dom,_) :: rest => .arrow dom (selectArrow result rest)

/-- Success of the exact finite application tester uses the genuine
candidate address for each original argument. No endpoint substitution
or numerical graph reflection enters the object-language application proof. -/
def SelectChainComputable : Prop :=
  ∀ (i : Program 1) (L : Program 3) (fn : Program 5)
    (args : List (Ty × Program 5)) (result : Ty)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (out : OTerm α),
    Nonempty (Derivation B Γ (programGraph (selectRun i L fn args) (suc z) xs)) →
    Nonempty (Derivation B Γ (programGraph (selectResult L fn args) out xs)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (programGraph fn q (fun k => (xs k).relabel j))) →
      Nonempty (Derivation B Δ (formula (applicationGuard i L) (formulaType (selectArrow result args)) q))) →
    (∀ σ arg, (σ,arg) ∈ args →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        Nonempty (Derivation B Δ (programGraph arg q (fun k => (xs k).relabel j))) →
        Nonempty (Derivation B Δ (formula (applicationGuard i L) (formulaType σ) q))) →
    Nonempty (Derivation B Γ (formula (applicationGuard i L) (formulaType result) out))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
