module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveCalibrationTargets

/-! Read the actual lexical predicates through a coherent joined result window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalIntrinsicBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)

def finiteTypeProgram (s : Settings) (TV : Program 1) : Program 1 :=
  conjunction TV (literalMember s.window.1)

def lexicalBase (P : LexicalPrograms) : Program 2 :=
  lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements

def coherentWindow (s : Settings) (P : LexicalPrograms) (old : Program 2)
    (V TV M : Program 1) : Program 3 :=
  joinedAuxiliaryWindow s (coherentBase old (lexicalBase P))
    (selectedBiAuxType s (finiteTypeProgram s TV) TV) V TV M

def FiniteTypeProgramFit : Prop :=
  ∀ (s : Settings) (TV : Program 1), ActualTypeGuard TV →
    TypeGuardCalibrated s (finiteTypeProgram s TV)

def CoherentNonAuxWindow : Prop :=
  ∀ (s : Settings) (P : LexicalPrograms) (old : Program 2) (V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty prior : OTerm α),
    Nonempty (Derivation B Γ (unary termShape z (suc prior))) →
    Nonempty (Derivation B Γ (windowAt (coherentWindow s P old V TV M) ctx ty (suc prior))) →
    G B Γ old (suc ty) ![ctx,suc prior] ∧
    Nonempty (Derivation B Γ (lexicalReport P ctx (suc prior) ty))

def lexicalWindowLaw {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw ctx ty : OTerm α) : Formula α :=
  (windowAt Q ctx ty raw).imp (lexicalReport P ctx raw ty)

def lexicalWindowBody {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 2) :=
  lexicalWindowLaw P Q (raw.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def lexicalWindowAt {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (lexicalWindowBody P Q raw)

def lexicalWindowPredicate {α : Type} (P : LexicalPrograms) (Q : Program 3) : Formula (α ⊕ Fin 1) :=
  lexicalWindowAt P Q (.var (.inr 0))

def lexicalWindowBelow {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula α :=
  below (lexicalWindowPredicate P Q) raw

def CoherentWindowErasure : Prop :=
  ∀ (s : Settings) (F Decl DA R HV V TV M : Program 1) (old : Program 2),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Q := coherentWindow s P old V TV M
    HeaderedSyntaxLeaf (unitAuxSyntax V TV) →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
      Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) →
      Nonempty (Derivation B Γ (lexicalReport P ctx raw ty))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
