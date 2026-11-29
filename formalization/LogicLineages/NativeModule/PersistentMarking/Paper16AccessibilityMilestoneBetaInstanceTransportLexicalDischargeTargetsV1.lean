module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalApplicationCertificateConstructors (leftOf rightOf graph2)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1

def dischargeIndex : Program 3 := leftOf (.projection 0)
def dischargeType : Program 3 := rightOf (.projection 0)
def dischargeSame : Program 3 := .composition equalityTest ![dischargeType,.projection 2]
def dischargeDrop : Program 3 := branch dischargeSame (constantZero 3) (.projection 1)
def dischargePred : Program 3 := .composition predecessor (fun _ : Fin 1 => dischargeIndex)
def dischargeTail : Program 3 := .composition predecessor (fun _ : Fin 1 => .projection 1)
def dischargeEntry : Program 3 := .composition pairing ![dischargePred,dischargeType]
def dischargeKeep : Program 3 :=
  .composition .succ (fun _ : Fin 1 => .composition consCode ![dischargeEntry,dischargeTail])
def dischargeStep : Program 3 :=
  branch (.projection 1) (constantZero 3) (branch dischargeIndex dischargeDrop dischargeKeep)

/-- Same encoded requirements after opening a binder: zero is a type
mismatch; a positive report explicitly stores the native result list. -/
def requirementDischarge : Program 2 := listRec (constantOne 1) dischargeStep

def discharged {α : Type} (old binder output : OTerm α) : Formula α :=
  graph2 requirementDischarge output old binder

def LexicalDischargeNil : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binder : OTerm α),
    D B Γ (discharged z binder (suc z))

def LexicalDischargeZeroTail : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw entry tail binder : OTerm α),
    D B Γ (consGraph raw entry tail) →
    D B Γ (discharged tail binder z) →
    D B Γ (discharged raw binder z)

def LexicalDischargeNewest : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw entry tail binder ty output : OTerm α),
    D B Γ (consGraph raw entry tail) →
    D B Γ (requirementEntry entry z ty) →
    D B Γ (discharged tail binder (suc output)) →
    (D B Γ (eqn ty binder) → D B Γ (discharged raw binder (suc output))) ∧
    (D B Γ (eqn ty binder).not → D B Γ (discharged raw binder z))

def LexicalDischargeOlder : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw entry tail binder index ty output newEntry result : OTerm α),
    D B Γ (consGraph raw entry tail) →
    D B Γ (requirementEntry entry (suc index) ty) →
    D B Γ (discharged tail binder (suc output)) →
    D B Γ (requirementEntry newEntry index ty) →
    D B Γ (consGraph result newEntry output) →
    D B Γ (discharged raw binder (suc result))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
