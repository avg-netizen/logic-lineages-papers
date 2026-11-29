module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameArgsTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)

def lexicalMeasuredStrict (s : Settings) (F Decl DA R TV HV fallback : Program 1) : Program 3 :=
  let P := typedTermPrograms s F Decl DA R TV HV
  let V := zeroShiftSyntax P.syntaxGuard TV
  let C := measuredStrictCover V TV (namedMeasureBase (actualTermMeasure fallback))
  let T := selectedBiAuxType s (finiteTypeProgram s TV) TV
  let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase P)
  strictSealedWindow C s base T

/-- On an actual guarded parent tape, reveal the same argument row,
its lexical report and the original positive parser scratch code. -/
def OpenLexicalFrameTape : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV fallback : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag root arity slot : Nat) (kept : List Nat) (i : Fin 3)
    (ctx ty q w r : OTerm α) (goal : Formula α),
    let xs : Fin 3 → OTerm α := ![q,w,r]
    let A := typedArgsPrograms s F Decl DA R TV HV
    ConstructorFrameKind tag root arity slot kept →
    D B Γ (bit (onRaw (nodeGood (literal 1 root) arity) i) xs) →
    D B Γ (windowAt (lexicalMeasuredStrict s F Decl DA R TV HV fallback) ctx ty (xs i)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (args argsTy scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (frameSlot slot i) args ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (lexicalReport A (ctx.relabel j) args argsTy) →
      D B Δ (positiveGraph args scratch) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalFrameTapeTargetsV1
