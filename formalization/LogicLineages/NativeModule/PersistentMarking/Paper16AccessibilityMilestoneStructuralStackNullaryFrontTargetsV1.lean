module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

/-! A closed lexical-context front for the original nullary constructor shapes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def emptyField (n : Nat) : Program 1 := applyUnary zeroTest (field n)

def nullaryHead : Program 1 :=
  branch (header 4 2)
    (conjunction (header 5 5) (conjunction (emptyField 3) (emptyField 4)))
    (emptyField 1)

def closedContextCall (base : Program 2) : Program 2 :=
  .composition base ![constantZero 2,.projection 1]

def nullaryHeadBase (base : Program 2) : Program 2 :=
  branch (onRaw nullaryHead) base (branch contextParsed (constantZero 2) (closedContextCall base))

def NullaryHeadBaseCalibrated : Prop :=
  ∀ (s : Settings) (base : Program 2),
    IntrinsicWindowCalibrated s base → IntrinsicWindowCalibrated s (nullaryHeadBase base)

def NullaryPhysicalHeads : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head ty id : OTerm α),
    G B Γ nullaryHead (suc z) ![ordinaryKey head z] ∧
    G B Γ nullaryHead (suc z) ![numberedTerm head ty id z z]

def NullaryBaseAtParser : Prop :=
  ∀ (base : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw parsed out : OTerm α),
    G B Γ nullaryHead (suc z) ![raw] →
    G B Γ parser (suc parsed) ![ctx] →
    (G B Γ (nullaryHeadBase base) out ![ctx,raw] ↔ G B Γ base out ![z,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
