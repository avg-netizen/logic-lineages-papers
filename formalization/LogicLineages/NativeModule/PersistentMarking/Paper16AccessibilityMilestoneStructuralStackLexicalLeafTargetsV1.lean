module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalBoundWindowTargets

/-! A bound-variable root window selected by its actual lexical slot. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalGuard)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableGuard variableResult)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def boundWindowChecks (T : Program 1) : Program 2 := conjunction (variableGuard T) lexicalGuard

def boundWindowValue (T : Program 1) : Program 2 :=
  branch contextParsed (constantZero 2)
    (branch (normalize (boundWindowChecks T)) (constantZero 2) variableResult)

def boundFrontWindow (T : Program 1) (base : Program 2) : Program 2 :=
  branch (onRaw (header 1 2)) base (boundWindowValue T)

def BoundFrontWindowCalibrated : Prop :=
  ∀ (s : Settings) (T : Program 1) (base : Program 2),
    TypeGuardCalibrated s T → IntrinsicWindowCalibrated s base →
    IntrinsicWindowCalibrated s (boundFrontWindow T base)

def OpenBoundFrontWindow : Prop :=
  ∀ (T : Program 1) (base : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty idx parsed out : OTerm α),
    Nonempty (Derivation B Γ (unary parser (suc parsed) ctx)) →
    (G B Γ (boundFrontWindow T base) (suc out) ![ctx,boundTerm ty idx] ↔
      Nonempty (Derivation B Γ (unary T (suc z) ty)) ∧
      G B Γ slotCheck (suc z) ![idx,ctx,ty] ∧
      Nonempty (Derivation B Γ (eqn out ty)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
