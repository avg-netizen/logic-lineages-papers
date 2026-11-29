module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram coherentWindow)
open Paper16AccessibilityMilestoneStructuralStackCoherentReplayTargetsV2
  (CoherentReplayNonAuxRows CoherentWindowReplay)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1 (nullaryResultBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonExistsTargetsV1 (OpenLexicalSingletonTypedExists)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerTargetsV3 (OpenLexicalNonAuxCoverage)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2 (HeadResultGrammar)

def lexicalFormer (s : Settings) (F Decl DA R TV HV : Program 1) : Program 2 :=
  nullaryResultBase s (lexicalBase (typedTermPrograms s F Decl DA R TV HV))
    (selectedBiAuxType s (finiteTypeProgram s TV) TV)

def lexicalFreshWindow (s : Settings) (F Decl DA R TV HV M : Program 1) : Program 3 :=
  let P := typedTermPrograms s F Decl DA R TV HV
  coherentWindow s P (lexicalFormer s F Decl DA R TV HV) (zeroShiftSyntax P.syntaxGuard TV) TV M

def OpenLexicalCoherentFresh : Prop :=
  CoherentWindowReplay → OpenLexicalSingletonTypedExists →
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV M : Program 1),
    let P := typedTermPrograms s F Decl DA R TV HV
    CoherentReplayNonAuxRows s P (lexicalFormer s F Decl DA R TV HV) TV M →
    FreshRawInstance (lexicalFreshWindow s F Decl DA R TV HV M) (lexicalInstanceProgram F Decl TV HV)

def OpenLexicalCoherentFreshWithCover : Prop :=
  CoherentWindowReplay → OpenLexicalSingletonTypedExists →
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV M : Program 1), HeadResultGrammar s Decl →
    OpenLexicalNonAuxCoverage s (typedTermPrograms s F Decl DA R TV HV) TV M →
    FreshRawInstance (lexicalFreshWindow s F Decl DA R TV HV M) (lexicalInstanceProgram F Decl TV HV)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
