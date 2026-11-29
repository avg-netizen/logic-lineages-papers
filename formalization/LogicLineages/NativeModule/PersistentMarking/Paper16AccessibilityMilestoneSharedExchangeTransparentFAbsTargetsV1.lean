module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets

/-! Replace the opaque original tag-five branch by its exact physical
lambda emitter with both original syntax guards and literal empty payload. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowRootDispatchAlgorithm (fixed)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsLiteral)

def transparentFAbsLeaf (V : Program 1) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 5 then conjunction (guard 5 0)
    (conjunction (onRaw V 0) (conjunction (onRaw V 2) fAbsLiteral))
  else old tag

def TransparentFAbsLeafFit : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (V : Program 1) (old : Nat → Program 3),
    ActualRawSyntax V → LeafFit (fixed entries heads) old →
    LeafFit (fixed entries heads) (transparentFAbsLeaf V old)

def OpenTransparentFAbsLeaf : Prop :=
  ∀ (V : Program 1) (old : Nat → Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r : OTerm α),
    let xs := ![q,payload,r]
    D B Γ (bit (guard 5 0) xs) →
    D B Γ (unary V (suc z) q) →
    D B Γ (unary V (suc z) r) →
    D B Γ (bit fAbsLiteral xs) →
    D B Γ (bit (transparentFAbsLeaf V old 5) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1
