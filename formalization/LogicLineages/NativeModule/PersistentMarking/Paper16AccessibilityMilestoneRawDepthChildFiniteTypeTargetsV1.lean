module

public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSettingsGrammarGuardDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxWindowMemoTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

/-! The finite-result front on the intrinsic lexical leaf. It retains
the exact positive output after checking the decoded type in the
grammar list already used by the original fixed settings. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated intrinsicWindow)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowScalarAlgorithm (Settings)

def finiteResultCheck (s : Settings) : Program 1 :=
  .composition (grammarTypeAt s) (fun _ : Fin 1 => predecessor)

def finiteResultFilter (s : Settings) : Program 1 :=
  branch (normalize (finiteResultCheck s)) (constantZero 1) (.projection 0)

def finiteResultBase (s : Settings) (base : Program 2) : Program 2 :=
  .composition (finiteResultFilter s) (fun _ : Fin 1 => base)

def IntrinsicResultSupported (s : Settings) : Prop :=
  ∀ ctx raw ty, intrinsicWindow s ctx raw = ty + 1 → ty ∈ s.types

def FixedIntrinsicResultSupported : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), IntrinsicResultSupported (fixed S K)

def FiniteResultBaseCalibration : Prop :=
  ∀ (s : Settings) (base : Program 2),
    IntrinsicResultSupported s → IntrinsicWindowCalibrated s base →
    IntrinsicWindowCalibrated s (finiteResultBase s base)

def OpenFiniteResultBase : Prop :=
  ∀ (s : Settings) (base : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw out : OTerm α),
    Nonempty (Derivation B Γ (programGraph (finiteResultBase s base) (suc out) ![ctx,raw])) ↔
    Nonempty (Derivation B Γ (programGraph base (suc out) ![ctx,raw])) ∧
    Nonempty (Derivation B Γ (literalMembership s.types out))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
