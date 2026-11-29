module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundLeafTargetsV1

/-! Typed bound policy for the original simultaneous matrix and its exact addressed frame. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedMatrixPolicyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext slotCheck)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameEntry)
open Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1 (binderDepth)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1 (lexicalStackFrame)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (OpenLexicalMatrixBoundPolicy matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def TypedStackEntryImage (P : LexicalPrograms) (scalar : Program 1) (H : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (depth dstBase dst parsed ty addr before : OTerm α) (goal : Formula α),
    G B Γ dropContext dstBase ![depth,dst] →
    Nonempty (Derivation B Γ (parserGraph (suc parsed) dst)) →
    G B Γ (typedFrameEntry scalar) (suc z) ![rawCons ty addr,suc before,dstBase] →
    G B Γ scalar (suc z) ![addr] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw image : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ rawLeast raw ![addr.relabel j] →
      G B Δ H (suc image) ![raw,depth.relabel j] →
      (Nonempty (Derivation B Δ (eqn (depth.relabel j) z)) → Nonempty (Derivation B Δ (eqn raw image))) →
      Nonempty (Derivation B Δ (lexicalReport P (dst.relabel j) image (ty.relabel j))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def TypedBoundLeafReplay (P : LexicalPrograms) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (src ty old : OTerm α),
    Nonempty (Derivation B Γ (lexicalReport P src (namedTerm 1 ty old) ty)) →
    G B Γ slotCheck (suc z) ![old,src,ty] ∧
    (∀ (dst parsed index : OTerm α),
      Nonempty (Derivation B Γ (parserGraph (suc parsed) dst)) →
      G B Γ slotCheck (suc z) ![index,dst,ty] →
      Nonempty (Derivation B Γ (lexicalReport P dst (namedTerm 1 ty index) ty)))

def TypedStackExposedBound : Prop :=
  ∀ (P : LexicalPrograms) (scalar : Program 1) (H : Program 2),
    TypedStackEntryImage P scalar H → TypedBoundLeafReplay P →
  ∀ (positive : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries pred src dst ty old count parsed out : OTerm α),
    let depth := binderDepth positive pred
    Nonempty (Derivation B Γ (eqn old (OrdinaryArithmetic.addTerm depth count))) →
    Nonempty (Derivation B Γ (matrixContextAt (lexicalStackFrame scalar) entries depth src dst)) →
    Nonempty (Derivation B Γ (parserGraph (suc parsed) dst)) →
    Nonempty (Derivation B Γ (lexicalReport P src (namedTerm 1 ty old) ty)) →
    Nonempty (Derivation B Γ (matrixColumnReport true (stackMatrixBound H)
      entries depth (namedTerm 1 ty old) out)) →
    Nonempty (Derivation B Γ (lexicalReport P dst out ty))

def TypedStackBoundPolicy : Prop :=
  ∀ (P : LexicalPrograms) (scalar : Program 1) (H : Program 2),
    TypedStackEntryImage P scalar H → TypedBoundLeafReplay P →
    OpenLexicalMatrixBoundPolicy P (lexicalStackFrame scalar) (stackMatrixBound H)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedMatrixPolicyTargetsV1
