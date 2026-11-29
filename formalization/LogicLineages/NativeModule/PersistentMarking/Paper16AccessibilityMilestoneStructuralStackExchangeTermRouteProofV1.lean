module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Read the original selected constructor branch and literal field equality on arbitrary terms.
Frozen target SHA-256 `a2e686c17b7a9d8cb467ca5cede866880bb4c05882033eb2fd5cbdd4f0e14667`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof
  (successorBranchIntro successorBranchElim zeroBranchIntro zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (binaryGraph)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary cursor field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell packedReports)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports packedBody)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
  (exchangeConjunctionZeroLeft exchangeConjunctionZeroRight)
open Paper16AccessibilityMilestoneStructuralStackExchangeTagProofV1 (exact_ExchangeTagReport)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenExchangeTermRoute : OpenExchangeTermRoute := by
  intro left right route B α Γ xs fb gb fp gp value ha hb fa ga
  induction route with
  | nil => exact Iff.rfl
  | cons head rest ih =>
    obtain ⟨tag,part⟩ := head
    let p := tagAt tag rawSource
    let q := tagAt tag rawTarget
    let test := conjunction p q
    let restRoute := exchangeTermRoute rest
    have l := exact_ExchangeTagReport tag left rawSource B α Γ xs fb fp ha fa
    have r := exact_ExchangeTagReport tag right rawTarget B α Γ xs gb gp hb ga
    by_cases hl : left = tag
    · rw [if_pos hl] at l
      by_cases hr : right = tag
      · rw [if_pos hr] at r
        have pos : G B Γ test (suc z) xs := conjunctionAccept p q xs l r
        simp only [exchangeRouteAt,hl,hr,and_self,if_true,exchangeTermRoute]
        exact ⟨successorBranchElim test restRoute part value z xs pos,
          successorBranchIntro test restRoute part value z xs pos⟩
      · rw [if_neg hr] at r
        have zero : G B Γ test z xs := exchangeConjunctionZeroRight p q xs r
        simp only [exchangeRouteAt,hr,and_false,if_false,exchangeTermRoute]
        exact (Iff.intro (zeroBranchElim test restRoute part value xs zero)
          (zeroBranchIntro test restRoute part value xs zero)).trans ih
    · rw [if_neg hl] at l
      have zero : G B Γ test z xs := exchangeConjunctionZeroLeft p q xs l
      simp only [exchangeRouteAt,hl,false_and,if_false,exchangeTermRoute]
      exact (Iff.intro (zeroBranchElim test restRoute part value xs zero)
        (zeroBranchIntro test restRoute part value xs zero)).trans ih

private theorem indexedReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (root : OTerm α) (fields : List (OTerm α)) (j offset : Nat)
    (bounds : j < fields.length) (read : Reports B Γ root (cursor offset) fields) :
    D B Γ (unary (field (offset+j)) (fields.getD j z) root) := by
  induction j generalizing offset fields with
  | zero =>
    cases fields with
    | nil => simp at bounds
    | cons head rest =>
      simpa only [Nat.add_zero,field,List.getD_cons_zero] using read.1
  | succ j ih =>
    cases fields with
    | nil => simp at bounds
    | cons head rest =>
      have inner := ih rest (offset+1) (by simpa using bounds) read.2
      simpa only [Nat.add_succ,Nat.succ_add,List.getD_cons_succ] using inner

theorem exact_OpenPackedExchangeField : OpenPackedExchangeField := by
  intro B α Γ tag fields i bound
  let raw := rawCons tag (packedBody fields)
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) tag (packedBody fields)
  have allFields := packedReports raw cellTail fields ⟨.conjunctionRight (.conjunctionRight cell)⟩
  simpa only [Nat.zero_add] using indexedReport raw fields i 0 bound allFields

theorem exact_OpenExchangeFieldEquality : OpenExchangeFieldEquality := by
  intro i B α Γ xs left right u v
  let p := sourceField i
  let q := targetField i
  let calls : Fin 2 → Program 4 := ![p,q]
  let ys : Fin 2 → OTerm α := ![left,right]
  have reports (j : Fin 2) : G B Γ (calls j) (ys j) xs :=
    Fin.cases u (Fin.cases v (fun k => Fin.elim0 k)) j
  constructor
  · intro held
    exact equalityOfAcceptance left right (compositionRecover equalityTest calls (suc z) xs ys held reports)
  · intro same
    exact binaryGraph equalityTest p q (suc z) left right xs (equalityOfEqual left right same) u v

#print axioms exact_OpenExchangeTermRoute
#print axioms exact_OpenPackedExchangeField
#print axioms exact_OpenExchangeFieldEquality

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1
