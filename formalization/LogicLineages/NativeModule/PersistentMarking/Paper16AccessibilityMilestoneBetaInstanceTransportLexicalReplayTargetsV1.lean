module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1

def lexicalDischargeAt : Program 3 := .composition requirementDischarge ![.projection 0,.projection 1]
def lexicalResult : Program 3 := .composition predecessor (fun _ : Fin 1 => lexicalDischargeAt)
def lexicalResultCheck : Program 3 := .composition requirementCheck ![lexicalResult,.projection 2]
def lexicalCheckDischarged : Program 3 := branch lexicalDischargeAt (constantZero 3) lexicalResultCheck

def dischargedHolds {α : Type} (raw binder ctx : OTerm α) : Formula α :=
  graph3 lexicalCheckDischarged (suc z) raw binder ctx

def lexicalReplay {α : Type} (raw binder ctx : OTerm α) : Formula α :=
  let input := requirementsHold raw (rawCons binder ctx)
  let output := dischargedHolds raw binder ctx
  (input.imp output) ⊓ (output.imp input)

def lexicalReplayMatrix {α : Type} (raw : OTerm α) : Formula (α ⊕ Fin 2) :=
  lexicalReplay (raw.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def lexicalReplayAt {α : Type} (raw : OTerm α) : Formula α :=
  allBlock (lexicalReplayMatrix raw)

def lexicalReplayPredicate {α : Type} : Formula (α ⊕ Fin 1) :=
  lexicalReplayAt (.var (.inr 0))

def lexicalReplayBelow {α : Type} (raw : OTerm α) : Formula α :=
  below lexicalReplayPredicate raw

def OpenDischargedHolds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw binder ctx result : OTerm α),
    D B Γ (discharged raw binder (suc result)) →
    (D B Γ (dischargedHolds raw binder ctx) ↔ D B Γ (requirementsHold result ctx))

def OpenDischargedRejects : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw binder ctx : OTerm α),
    D B Γ (discharged raw binder z) →
    D B Γ (dischargedHolds raw binder ctx) →
    D B Γ (⊥ : Formula α)

def LexicalReplayStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (lexicalReplayBelow raw) → D B Γ (lexicalReplayAt raw)

/-- Actual literal binder discharge preserves the ability of the whole
original requirement list to read its lexical context. -/
def OpenLexicalReplay : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (lexicalReplayAt raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
