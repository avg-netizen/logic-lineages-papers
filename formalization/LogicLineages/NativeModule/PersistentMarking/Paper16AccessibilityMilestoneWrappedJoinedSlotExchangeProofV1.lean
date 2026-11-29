module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def bagEdge (a b : OTerm α) : Formula α :=
  programGraph rawExchangeBag (suc z) ![a,b]

private def listEdge (H : Program 2) (Decl : Program 1) (a b : OTerm α) : Formula α :=
  programGraph (exchangeProjection false H Decl rawExchangeBag) (suc z) ![a,b]

private def oneDirection (H : Program 2) (Decl : Program 1) (a b : OTerm α) : Formula α :=
  eqn a b ⊔ (bagEdge a b ⊔ listEdge H Decl a b)

private theorem byEither (p q : Formula α) {goal : Formula α}
    (held : D B Γ (p ⊔ q))
    (left : D B (p :: Γ) goal) (right : D B (q :: Γ) goal) : D B Γ goal := by
  obtain ⟨h⟩ := held
  obtain ⟨l⟩ := left
  obtain ⟨r⟩ := right
  exact ⟨disjunctionElimination h (.implicationIntroduction l) (.implicationIntroduction r)⟩

private theorem slotEqual (H : Program 2) (Decl : Program 1) (a b : OTerm α)
    (same : D B Γ (eqn a b)) : D B Γ (slotExchange H Decl a b) := by
  unfold slotExchange
  exact same.map orLeft

private theorem fromBothDirections (H : Program 2) (Decl : Program 1) (a b : OTerm α)
    (forward : D B Γ (oneDirection H Decl a b)) (reverse : D B Γ (oneDirection H Decl b a)) :
    D B Γ (slotExchange H Decl a b) := by
  let X := listEdge H Decl a b
  let Y := listEdge H Decl b a
  let p := bagEdge a b
  let q := bagEdge b a
  apply byEither (eqn a b) (p ⊔ X) forward
  · exact slotEqual H Decl a b hyp
  · apply byEither p X hyp
    · unfold slotExchange
      exact ⟨orRight (orLeft (.hypothesis List.mem_cons_self))⟩
    · have other : D B (X :: (p ⊔ X) :: Γ) (oneDirection H Decl b a) := wk (wk reverse)
      apply byEither (eqn b a) (q ⊔ Y) other
      · exact slotEqual H Decl a b (hyp.map symm)
      · apply byEither q Y hyp
        · unfold slotExchange
          exact ⟨orRight (orRight (orLeft (.hypothesis List.mem_cons_self)))⟩
        · have first : D B (Y :: (q ⊔ Y) :: X :: (p ⊔ X) :: Γ) X := wk (wk hyp)
          obtain ⟨old⟩ := first
          unfold slotExchange
          exact ⟨orRight (orRight (orRight
            (.conjunctionIntroduction old (.hypothesis List.mem_cons_self))))⟩

private theorem ordinaryDirection (H : Program 2) (Decl : Program 1) (h a k b : OTerm α)
    (edge : D B Γ (programGraph (exchangeProjection true H Decl rawExchangeBag) (suc z)
      ![packedEndpoint 4 [h,a],packedEndpoint 4 [k,b] ])) :
    D B Γ (oneDirection H Decl a b) := by
  let p := programGraph H (suc z) ![h,k] ⊓
    (programGraph (comparedDeclaration Decl) (suc z) ![h,k] ⊓ bagEdge a b)
  let q := eqn h k ⊓ listEdge H Decl a b
  have parts : D B Γ (p ⊔ q) :=
    (exact_OpenExchangeTermParts H Decl rawExchangeBag 4 2 B α Γ [h,a] [k,b] (by decide) rfl rfl).mp edge
  apply byEither p q parts
  · unfold oneDirection
    exact ⟨orRight (orLeft (.conjunctionRight (.conjunctionRight
      (.hypothesis List.mem_cons_self))))⟩
  · unfold oneDirection
    exact ⟨orRight (orRight (.conjunctionRight (.hypothesis List.mem_cons_self)))⟩

private theorem numberedDirections (H : Program 2) (Decl : Program 1)
    (h t k a e h' t' k' b f : OTerm α)
    (edge : D B Γ (programGraph (exchangeProjection true H Decl rawExchangeBag) (suc z)
      ![packedEndpoint 5 [h,t,k,a,e],packedEndpoint 5 [h',t',k',b,f] ])) :
    D B Γ (oneDirection H Decl a b) ∧ D B Γ (oneDirection H Decl e f) := by
  let root := programGraph H (suc z) ![h,h'] ⊓ (bagEdge a b ⊓ eqn e f)
  let lowerBase := listEdge H Decl a b ⊓ eqn e f
  let lowerExtra := eqn a b ⊓ listEdge H Decl e f
  let lower := eqn h h' ⊓ (lowerBase ⊔ lowerExtra)
  obtain ⟨parts⟩ :=
    (exact_OpenExchangeTermParts H Decl rawExchangeBag 5 5 B α Γ
      [h,t,k,a,e] [h',t',k',b,f] (by decide) rfl rfl).mp edge
  have either : D B Γ (root ⊔ lower) := ⟨.conjunctionRight (.conjunctionRight parts)⟩
  constructor
  · apply byEither root lower either
    · unfold oneDirection
      exact ⟨orRight (orLeft (.conjunctionLeft (.conjunctionRight
        (.hypothesis List.mem_cons_self))))⟩
    · apply byEither lowerBase lowerExtra (andR (hyp (f := lower)))
      · unfold oneDirection
        exact ⟨orRight (orRight (.conjunctionLeft (.hypothesis List.mem_cons_self)))⟩
      · unfold oneDirection
        exact ⟨orLeft (.conjunctionLeft (.hypothesis List.mem_cons_self))⟩
  · apply byEither root lower either
    · unfold oneDirection
      exact ⟨orLeft (.conjunctionRight (.conjunctionRight (.hypothesis List.mem_cons_self)))⟩
    · apply byEither lowerBase lowerExtra (andR (hyp (f := lower)))
      · unfold oneDirection
        exact ⟨orLeft (.conjunctionRight (.hypothesis List.mem_cons_self))⟩
      · unfold oneDirection
        exact ⟨orRight (orRight (.conjunctionRight (.hypothesis List.mem_cons_self)))⟩

theorem exact_OpenOrdinaryPackedSlotExchange : OpenOrdinaryPackedSlotExchange := by
  intro H Decl B α Γ h a k b X l r forward reverse
  exact ⟨fromBothDirections H Decl a b (ordinaryDirection H Decl h a k b forward)
    (ordinaryDirection H Decl k b h a reverse), slotEqual H Decl z z ⟨refl z⟩⟩

theorem exact_OpenNumberedPackedSlotExchange : OpenNumberedPackedSlotExchange := by
  intro H Decl B α Γ h t k a e h' t' k' b f X l r forward reverse
  obtain ⟨lb,le⟩ := numberedDirections H Decl h t k a e h' t' k' b f forward
  obtain ⟨rb,re⟩ := numberedDirections H Decl h' t' k' b f h t k a e reverse
  exact ⟨fromBothDirections H Decl a b lb rb,fromBothDirections H Decl e f le re⟩

#print axioms exact_OpenOrdinaryPackedSlotExchange
#print axioms exact_OpenNumberedPackedSlotExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeProofV1
