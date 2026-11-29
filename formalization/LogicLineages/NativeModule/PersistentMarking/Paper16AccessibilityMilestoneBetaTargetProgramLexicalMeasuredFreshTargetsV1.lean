module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalCoverageTargetsV2

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredFreshTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2 (HeadResultGrammar)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance)

/-- Actual measured coherent Fresh law, with no replay, coverage or
singleton-existence supplier assumed. The window and substitution are fixed. -/
def OpenLexicalMeasuredFresh : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV fallback : Program 1), HeadResultGrammar s Decl →
    FreshRawInstance
      (lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase (actualTermMeasure fallback)))
      (lexicalInstanceProgram F Decl TV HV)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasuredFreshTargetsV1
