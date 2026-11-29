module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

/-! The actual admitted instance either uses identity at zero or has
an exact addressed environment with the typed prefix check. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

def AdmittedInstanceCases : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (e q r : OTerm α) (goal : Formula α),
    let old := stackInstance scalar (frameInstanceCore least (cursorSeed seed))
    let new := stackInstance scalar (admittedFrameCore scalar least seed)
    G B Γ new (suc z) ![e,q,r] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (e.relabel j) z)) →
      G B Δ old (suc z) ![e.relabel j,q.relabel j,r.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst bare : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (e.relabel j) (frameTerm src dst bare))) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] →
      G B Δ old (suc z) ![e.relabel j,q.relabel j,r.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def AdmittedInstanceErase : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    G B Γ (stackInstance scalar (admittedFrameCore scalar least seed)) (suc z) ![e,q,r] →
    G B Γ (stackInstance scalar (frameInstanceCore least (cursorSeed seed))) (suc z) ![e,q,r]

def AdmittedInstanceAtZero : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    Nonempty (Derivation B Γ (eqn e z)) →
    (G B Γ (stackInstance scalar (admittedFrameCore scalar least seed)) (suc z) ![e,q,r] ↔
    G B Γ (stackInstance scalar (frameInstanceCore least (cursorSeed seed))) (suc z) ![e,q,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesTargetsV1

