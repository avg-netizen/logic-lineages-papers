module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! Move the one actual focused occurrence to the front of each decoded
list. Both permutations retain one common multiset remainder. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def FocusCutData {α : Type} (a b left right kept peeledLeft peeledRight : OTerm α) : Formula α :=
  consGraph peeledLeft a kept ⊓
    (consGraph peeledRight b kept ⊓
      (programGraph permutation (suc z) ![left,peeledLeft] ⊓
        programGraph permutation (suc z) ![right,peeledRight]))

def FocusCutMatrix {α : Type} (a b left right : OTerm α) : Formula (α ⊕ Fin 3) :=
  FocusCutData (a.relabel Sum.inl) (b.relabel Sum.inl) (left.relabel Sum.inl) (right.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))

def FocusScratchCut {α : Type} (a b left right : OTerm α) : Formula α :=
  block (FocusCutMatrix a b left right)

def FocusCutPremises {α : Type} (position left right a b leftScratch rightScratch : OTerm α) :
    Formula α :=
  programGraph contextFocus (rawCons a b) ![position,left,right] ⊓
    (unary parser (suc leftScratch) left ⊓ unary parser (suc rightScratch) right)

def FocusCutClause {α : Type} (position : OTerm α) (v : Fin 6 → OTerm α) : Formula α :=
  (FocusCutPremises position (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)).imp
    (FocusScratchCut (v 2) (v 3) (v 4) (v 5))

def FocusCutRowMatrix {α : Type} (position : OTerm α) : Formula (α ⊕ Fin 6) :=
  FocusCutClause (position.relabel Sum.inl) (fun i => .var (.inr i))

def FocusCutRow {α : Type} (position : OTerm α) : Formula α :=
  allBlock (FocusCutRowMatrix position)

def OpenExtendContextFocusCut : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head a b left right leftTail rightTail : OTerm α),
    D B Γ (consGraph left head leftTail) →
    D B Γ (consGraph right head rightTail) →
    D B Γ (FocusScratchCut a b leftTail rightTail) →
    D B Γ (FocusScratchCut a b left right)

def OpenContextFocusCut : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (position left right a b leftScratch rightScratch : OTerm α),
    D B Γ (FocusCutPremises position left right a b leftScratch rightScratch) →
    D B Γ (FocusScratchCut a b leftScratch rightScratch)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
