module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFoldBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1

/-! Every original argument exchange alternative selects the same
sorted, checked scratch and repacked coordinate at the two real endpoints. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (baseSlots extraSlots scratchBag coordinateBag)
open Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldTargetsV1 (LexicalChildAddressTransfer)
open Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1 (slotExchange)

def SharedSlotBags {α : Type} (B : Positive (Fin 1)) (Γ : List (Formula α))
    (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (x y : OTerm α) (goal : Formula α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch bag : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    D B Δ (unary (scratchBag i G types extras) scratch (x.relabel j)) →
    D B Δ (unary (scratchBag i G types extras) scratch (y.relabel j)) →
    D B Δ (unary (coordinateBag i G types extras) bag (x.relabel j)) →
    D B Δ (unary (coordinateBag i G types extras) bag (y.relabel j)) →
    D B Δ (goal.relabel j)

def OpenEqualConstructorSlotBags : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y ctx a b : OTerm α) (goal : Formula α),
    let read := if extras then extraSlots else baseSlots
    D B Γ (unary rawContext ctx x) → D B Γ (unary rawContext ctx y) →
    D B Γ (unary read a x) → D B Γ (unary read b y) →
    D B Γ (eqn a b) →
    SharedSlotBags B Γ i G types extras x y goal → D B Γ goal

def OpenTypedConstructorSlotBags : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (head : Program 2)
    (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y ctx a b aTy bTy : OTerm α) (goal : Formula α),
    let read := if extras then extraSlots else baseSlots
    let A := typedArgsPrograms s F Decl DA R TV HV
    LexicalChildAddressTransfer s F Decl DA R TV HV head G types →
    D B Γ (unary rawContext ctx x) → D B Γ (unary rawContext ctx y) →
    D B Γ (unary read a x) → D B Γ (unary read b y) →
    D B Γ (lexicalReport A ctx a aTy) → D B Γ (lexicalReport A ctx b bTy) →
    D B Γ (slotExchange head Decl a b) →
    SharedSlotBags B Γ i G types extras x y goal → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotBagsTargetsV1
