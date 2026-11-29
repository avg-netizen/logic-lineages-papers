module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions

/-! The finite transparent Select branch retains the exact original flag,
parsed lookup in range, and actual ordered route result. The original leaf
supplies the branch outside the selected annotation menu. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalRawListRecursion (drop)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectDecoded rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectTypeMember rawSelectPrefixBranches)

def rawSelectFlag : Program 3 := .composition ltTest ![frameSlot 0 1,literal 3 2]

def rawSelectParsed : Program 3 :=
  branch (frameSlot 0 1) (.composition parser ![frameSlot 3 0]) (.composition parser ![frameSlot 4 0])

def rawSelectDrop : Program 3 := .composition drop ![frameSlot 1 1,rawSelectDecoded]

def transparentSelectCheck (V Ann : Program 1) (K : List Ty) : Program 3 :=
  conjunction (onRaw V 0) (conjunction (onRaw V 2)
    (conjunction rawSelectLookupCheck (conjunction rawSelectFlag
      (conjunction (nonzeroBit rawSelectParsed) (conjunction (nonzeroBit rawSelectDrop)
        (rawSelectPrefixBranches Ann (selectRoutes K)))))))

def guardedTransparentSelectLeaf (V Ann : Program 1) (K : List Ty)
    (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 2 then branch (guard 2 3) (constantZero 3)
    (branch (rawSelectTypeMember Ann K) (old 2) (transparentSelectCheck V Ann K))
  else old tag

def GuardedTransparentSelectLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V Ann : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    ActualRawSyntax V → AnnotationTypeFit Ann → LeafFit rules old →
    LeafFit rules (guardedTransparentSelectLeaf V Ann K old)

structure TransparentSelectReports (V Ann : Program 1) (K : List Ty) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (q payload r : OTerm α) : Prop where
  source : D B Γ (unary V (suc z) q)
  target : D B Γ (unary V (suc z) r)
  lookup : D B Γ (bit rawSelectLookupCheck ![q,payload,r])
  flag : D B Γ (bit rawSelectFlag ![q,payload,r])
  parsed : D B Γ (bit (nonzeroBit rawSelectParsed) ![q,payload,r])
  inside : D B Γ (bit (nonzeroBit rawSelectDrop) ![q,payload,r])
  route : D B Γ (bit (rawSelectPrefixBranches Ann (selectRoutes K)) ![q,payload,r])

def OpenGuardedTransparentSelect : Prop :=
  ∀ (V Ann : Program 1) (K : List Ty) (old : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    let xs := ![q,payload,r]
    let real := TransparentSelectReports V Ann K B Γ q payload r
    let run := D B Γ (bit (guardedTransparentSelectLeaf V Ann K old 2) xs)
    D B Γ (bit (guard 2 3) xs) → D B Γ (bit (rawSelectTypeMember Ann K) xs) →
    (run → real) ∧ (real → run)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV1
