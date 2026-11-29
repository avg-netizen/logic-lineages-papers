module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxWindowMemoTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets
public import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization List.Vector
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowLexicalAlgorithm (requirements)
open NumberedWindowAnnotationAlgorithm (annotations)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1

def atContext (P : Program 1) : Program 2 := .composition P (fun _ : Fin 1 => .projection 0)
def atRawTerm (P : Program 1) : Program 2 := .composition P (fun _ : Fin 1 => .projection 1)
def admittedAtRaw (V Adm : Program 1) : Program 2 :=
  conjunction (atRawTerm V) (atRawTerm Adm)
def requirementPayload (Req : Program 1) : Program 2 :=
  .composition predecessor (fun _ : Fin 1 => atRawTerm Req)
def checkedAtContext (Req : Program 1) : Program 2 :=
  .composition requirementCheck ![requirementPayload Req,.projection 0]
def lexicalOwnType (Ann : Program 1) : Program 2 :=
  .composition .succ (fun _ : Fin 1 => atRawTerm Ann)
def chosenOwnType (Ann Req : Program 1) : Program 2 :=
  branch (normalize (checkedAtContext Req)) (constantZero 2) (lexicalOwnType Ann)
def guardedOwnType (Ann Req : Program 1) : Program 2 :=
  branch (atRawTerm Req) (constantZero 2) (chosenOwnType Ann Req)
def parsedOwnType (Ann Req : Program 1) : Program 2 :=
  branch (atContext parser) (constantZero 2) (guardedOwnType Ann Req)

/-- The original intrinsic result, factored into context-independent
raw properties and one original sparse lexical context observation. -/
def lexicalIntrinsicBase (V Ann Adm Req : Program 1) : Program 2 :=
  branch (normalize (admittedAtRaw V Adm)) (constantZero 2) (parsedOwnType Ann Req)

def AnnotationFit (Ann : Program 1) : Prop :=
  ∀ raw, evaluate Ann (raw ::ᵥ nil) = (annotations raw).1

def AdmissionFit (s : Settings) (Adm : Program 1) : Prop :=
  ∀ raw, evaluate Adm (raw ::ᵥ nil) = ((NumberedWindowAdmissionAlgorithm.bits s.window raw).1).toNat

def RawRequirementsFit (Req : Program 1) : Prop :=
  ∀ raw, evaluate Req (raw ::ᵥ nil) = positiveRequirementCode (requirements raw).1

def LexicalIntrinsicBaseFit : Prop :=
  ∀ (s : Settings) (V Ann Adm Req : Program 1),
    ActualRawSyntax V → AnnotationFit Ann → AdmissionFit s Adm → RawRequirementsFit Req →
    IntrinsicWindowCalibrated s (lexicalIntrinsicBase V Ann Adm Req)

def lexicalWindowReport {α : Type} (V Ann Adm Req : Program 1)
    (ctx raw ty : OTerm α) : Formula α :=
  graph2 (lexicalIntrinsicBase V Ann Adm Req) (suc ty) ctx raw

def LexicalIntrinsicReports {α : Type} (B : Positive (Fin 1)) (Γ : List (Formula α))
    (V Ann Adm Req : Program 1) (ctx raw ty parsed need : OTerm α) : Prop :=
  D B Γ (unary V (suc z) raw) ∧
  D B Γ (unary Adm (suc z) raw) ∧
  D B Γ (unary Ann ty raw) ∧
  D B Γ (unary Req (suc need) raw) ∧
  D B Γ (parserGraph (suc parsed) ctx) ∧
  D B Γ (requirementsHold need ctx)

def OpenLexicalIntrinsicIntro : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (V Ann Adm Req : Program 1)
    (ctx raw ty parsed need : OTerm α),
    LexicalIntrinsicReports B Γ V Ann Adm Req ctx raw ty parsed need →
    D B Γ (lexicalWindowReport V Ann Adm Req ctx raw ty)

def OpenLexicalIntrinsicCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (V Ann Adm Req : Program 1)
    (ctx raw ty : OTerm α) (goal : Formula α),
    D B Γ (lexicalWindowReport V Ann Adm Req ctx raw ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (parsed need : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      LexicalIntrinsicReports B Δ V Ann Adm Req (ctx.relabel j) (raw.relabel j)
        (ty.relabel j) parsed need →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
