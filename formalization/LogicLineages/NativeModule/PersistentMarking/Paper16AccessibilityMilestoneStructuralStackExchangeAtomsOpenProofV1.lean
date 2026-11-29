module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Open positive bag exchange uses the original parsing and actual scratch permutation reports.
Frozen target SHA-256 `95eb800b9a7fda0b603e92038794d71a8871433c0c8c82fd228acd709589a244`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parserAt (i : Fin 2) (xs : Fin 2 → OTerm α) (k : OTerm α)
    (parsed : G B Γ parser (suc k) ![xs i]) :
    G B Γ (rawBagParser i) (suc k) xs := by
  exact compositionValue parser (fun _ : Fin 1 => .projection i) (suc k)
    xs ![xs i] parsed (fun j => Fin.cases (projectionValue i xs) (fun e => Fin.elim0 e) j)

private theorem payloadAt (i : Fin 2) (xs : Fin 2 → OTerm α) (k : OTerm α)
    (parsed : G B Γ (rawBagParser i) (suc k) xs) :
    G B Γ (rawBagPayload i) k xs := by
  exact compositionValue predecessor (fun _ : Fin 1 => rawBagParser i) k
    xs ![suc k] (predecessorSuccessor k) (fun j => Fin.cases parsed (fun e => Fin.elim0 e) j)

theorem exact_RawExchangeBagReports : RawExchangeBagReports := by
  intro B α Γ a b da db ha hb
  let xs : Fin 2 → OTerm α := ![a,b]
  let ps : Fin 2 → Program 2 := ![rawBagPayload 0,rawBagPayload 1]
  let perm : Program 2 := .composition permutation ps
  have left := parserAt 0 xs da ha
  have right := parserAt 1 xs db hb
  have inputs (j : Fin 2) : G B Γ (ps j) ((![da,db] : Fin 2 → OTerm α) j) xs :=
    Fin.cases (payloadAt 0 xs da left)
      (Fin.cases (payloadAt 1 xs db right) (fun e => Fin.elim0 e)) j
  constructor
  · intro held
    have tail := successorBranchElim (rawBagParser 0) (constantZero 2)
      (branch (rawBagParser 1) (constantZero 2) perm) (suc z) da xs left held
    have counted := successorBranchElim (rawBagParser 1) (constantZero 2) perm
      (suc z) db xs right tail
    exact compositionRecover permutation ps (suc z) xs ![da,db] counted inputs
  · intro held
    have counted := compositionValue permutation ps (suc z) xs ![da,db] held inputs
    have tail := successorBranchIntro (rawBagParser 1) (constantZero 2) perm
      (suc z) db xs right counted
    exact successorBranchIntro (rawBagParser 0) (constantZero 2)
      (branch (rawBagParser 1) (constantZero 2) perm) (suc z) da xs left tail

#print axioms exact_RawExchangeBagReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1
