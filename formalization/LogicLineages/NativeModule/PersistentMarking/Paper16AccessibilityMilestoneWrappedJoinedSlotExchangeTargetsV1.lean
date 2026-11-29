module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1

/-! Both original constructor term columns expose precise alternatives
for each original slot list, including the unchanged coordinate. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

def slotExchange {α : Type} (H : Program 2) (Decl : Program 1) (a b : OTerm α) : Formula α :=
  eqn a b ⊔ (programGraph rawExchangeBag (suc z) ![a,b] ⊔
    (programGraph rawExchangeBag (suc z) ![b,a] ⊔
      (programGraph (exchangeProjection false H Decl rawExchangeBag) (suc z) ![a,b] ⊓
        programGraph (exchangeProjection false H Decl rawExchangeBag) (suc z) ![b,a])))

def OpenOrdinaryPackedSlotExchange : Prop :=
  ∀ (H : Program 2) (Decl : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h a k b : OTerm α),
    let X := exchangeProjection true H Decl rawExchangeBag
    let l := packedEndpoint 4 [h,a]
    let r := packedEndpoint 4 [k,b]
    D B Γ (programGraph X (suc z) ![l,r]) → D B Γ (programGraph X (suc z) ![r,l]) →
    D B Γ (slotExchange H Decl a b) ∧ D B Γ (slotExchange H Decl z z)

def OpenNumberedPackedSlotExchange : Prop :=
  ∀ (H : Program 2) (Decl : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h t k a e h' t' k' b f : OTerm α),
    let X := exchangeProjection true H Decl rawExchangeBag
    let l := packedEndpoint 5 [h,t,k,a,e]
    let r := packedEndpoint 5 [h',t',k',b,f]
    D B Γ (programGraph X (suc z) ![l,r]) → D B Γ (programGraph X (suc z) ![r,l]) →
    D B Γ (slotExchange H Decl a b) ∧ D B Γ (slotExchange H Decl e f)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1
