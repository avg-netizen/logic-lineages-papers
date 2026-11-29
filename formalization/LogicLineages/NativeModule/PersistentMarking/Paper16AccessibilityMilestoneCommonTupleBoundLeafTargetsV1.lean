module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets

/-! The extra lexical report needed by a bound named leaf in the coherent base.
The inputs are the actual parsed context and selected finite type guard; no
calibration is used to infer an open object-language graph. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)

def LexicalBoundLeaf : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty name parsed : OTerm α),
    Nonempty (Derivation B Γ (parserGraph (suc parsed) ctx)) →
    Nonempty (Derivation B Γ
      (unary (selectedBiAuxType s (finiteTypeProgram s TV) TV) (suc z) ty)) →
    Nonempty (Derivation B Γ (programGraph
      NumberedWindowInternalCoverLexicalSlotTargets.slotCheck (suc z) ![name,ctx,ty])) →
    Nonempty (Derivation B Γ (programGraph
      (lexicalBase (typedTermPrograms s F Decl DA R TV HV)) (suc ty) ![ctx,namedTerm 1 ty name]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1
