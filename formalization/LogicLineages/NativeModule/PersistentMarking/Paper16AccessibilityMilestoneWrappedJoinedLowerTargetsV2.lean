module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets

/-! Open arithmetic for the constructor Lower gate at exact selected
endpoints with the same symbolic head and raw slot lists. The local graph
laws operate in an arbitrary single source body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (baseSlots extraSlots scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode rankDispatch)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput lowerPayload)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2 (constructorProgramsAt)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

/-- The original scratch bag and its coordinate use the same selected calls
when the two physical addresses report the same context and slot list. -/
def SharedConstructorBagReports : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y ctx slots : OTerm α) (goal : Formula α),
    let read := if extras then extraSlots else baseSlots
    D B Γ (unary rawContext ctx x) → D B Γ (unary rawContext ctx y) →
    D B Γ (unary read slots x) → D B Γ (unary read slots y) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch bag : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary (scratchBag i G types extras) scratch (x.relabel j)) →
      D B Δ (unary (scratchBag i G types extras) scratch (y.relabel j)) →
      D B Δ (unary (coordinateBag i G types extras) bag (x.relabel j)) →
      D B Δ (unary (coordinateBag i G types extras) bag (y.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

/-- The original rank dispatch uses the same rank at matching symbolic heads. -/
def SharedConstructorRankReports : Prop :=
  ∀ (rows : List (Nat × Nat)) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y f : OTerm α) (goal : Formula α),
    D B Γ (unary headCode f x) → D B Γ (unary headCode f y) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rank : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary (rankDispatch rows) rank (x.relabel j)) →
      D B Δ (unary (rankDispatch rows) rank (y.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

/-- Reintroduce a genuine Lower call at its exact physical tape using the
actual constructor extension and its original selected physical leasts. -/
def ConstructorLowerAtSharedSlots : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (raw : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r f key label bs es : OTerm α),
    let Qc := constructorProgramsAt S K i W₀ L
    let w := rootWitnessTerm (lowerPayload : OTerm α)
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph L (suc (labelOutput f key (suc label) bs es)) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc (labelOutput f key label bs es)) ![ctx,ty,r]) →
    D B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Qc raw) (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2
