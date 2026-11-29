module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneNamedLeafMemoProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedResultWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalBoundWindowSelectedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafGrammarWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalCoverHeadWindowTargets (grammarHeadBase)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedResultTargets (namedResultBase)
open NumberedWindowInternalCoverNamedResultWindowProof (exact_OpenCoverNamedResultWindow)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalBoundBase)
open NumberedWindowInternalCoverLexicalBoundWindowSelectedProof (exact_OpenCoverLexicalBoundWindowSlot)
open NumberedWindowInternalCoverNamedLeafGrammarWindowProof (exact_OpenCoverNamedLeafGrammarWindowK)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (lambdaLexicalBase)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2 (exact_FreeWindowAtParsedContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1 (exact_AtomicSingletonRuns)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalSlotNewest)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1 (exact_InstalledBoundSyntax exact_BoundUnitSyntax)
open Paper16AccessibilityMilestoneVariableFrontSyntaxOpenProofV2 (exact_OpenVariableFrontSyntax)
open Paper16AccessibilityMilestoneNamedLeafMemoProofV2 (exact_NamedLeafUnitSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceTargetsV2

attribute [local irreducible] programGraph

theorem exact_LexicalNewestInstance : LexicalNewestInstance := by
  intro s W base H seed T TV seedV seedM V U Q codes guards B α Γ ctx bind ty result cod arg body
    lexical argWindow
  let preceding := grammarHeadBase s (numberedTypeBase s base)
  let actual := refitGuard s T
  let selected := lexicalResultBase s base T
  let M := namedMeasureBase seedM
  let Va := unitAuxSyntax V TV
  let C := measuredStrictCover V TV M
  let scope := rawCons bind ctx
  have slot := exact_OpenCoverLexicalBoundWindowSlot s (namedResultBase preceding) actual B α Γ
    scope ty z cod lexical.pastWindow
  have stored := exact_OpenCoverNamedResultWindow true s preceding actual B α Γ
    scope ty z cod lexical.pastWindow
  obtain ⟨binder⟩ := (exact_LexicalSlotNewest B α Γ bind ctx ty).1 slot
  obtain ⟨bodyType⟩ := stored
  have domain : D B Γ (literalMembership (finiteCodes W) bind) := by
    rw [← codes]
    exact lexical.domain
  have admissible : D B Γ (unary TV (suc z) ty) :=
    headTransport TV (suc z) bind ty Fin.elim0 ⟨binder⟩ (guards B α Γ bind domain).2
  have bound := exact_InstalledBoundSyntax TV seedV B α Γ ty z admissible
  have checkedTerm := exact_BoundUnitSyntax V TV B α Γ ty z bound
  have memo := ((exact_OpenJoinedAuxiliaryWindow s selected T V TV M ctx bind arg).1 argWindow).2
  obtain ⟨seen⟩ := exact_OpenCoveredMemoObservations C s selected T Va ctx bind arg memo
  have run : D B Γ (programGraph U (suc arg) ![arg,body]) :=
    (exact_AtomicSingletonRuns Va H seed B α Γ arg ty z ⟨Derivation.conjunctionRight seen⟩).2.2.1 checkedTerm
  exact ⟨run,strictWindowTypeMove Q ctx bind cod arg ⟨trans binder (symm bodyType)⟩ argWindow⟩

theorem exact_LexicalRetainedFreeInstance : LexicalRetainedFreeInstance := by
  intro s W base H seed T TV seedV seedM V U Q codes guards B α Γ ctx bind ty name result cod arg parsed body
    lexical context argWindow
  let preceding := grammarHeadBase s (numberedTypeBase s base)
  let actual := refitGuard s T
  let selected := lexicalResultBase s base T
  let M := namedMeasureBase seedM
  let Va := unitAuxSyntax V TV
  let C := measuredStrictCover V TV M
  let scope := rawCons bind ctx
  have stored := exact_OpenCoverNamedResultWindow false s preceding actual B α Γ
    scope ty name cod lexical.pastWindow
  have inTypes := exact_OpenCoverNamedLeafGrammarWindowK false s
    (lexicalBoundBase (namedResultBase preceding)) actual B α Γ scope ty name cod lexical.pastWindow
  have listed : D B Γ (literalMembership (finiteCodes W) ty) := by
    rw [← codes]
    exact inTypes
  obtain ⟨Tg,TVg⟩ := guards B α Γ ty listed
  let inner := boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaLexicalBase s base T)))
  have formed := exact_FreeWindowAtParsedContext s inner T TV seedV seedM B α Γ ctx ty name parsed
    context Tg TVg inTypes
  have checkedTerm := exact_NamedLeafUnitSyntax V TV B α Γ ty name
    (exact_OpenVariableFrontSyntax TV seedV B α Γ ty name (suc z) TVg)
  have memo := ((exact_OpenJoinedAuxiliaryWindow s selected T V TV M ctx bind arg).1 argWindow).2
  obtain ⟨seen⟩ := exact_OpenCoveredMemoObservations C s selected T Va ctx bind arg memo
  have run : D B Γ (programGraph U (suc body) ![arg,body]) :=
    (exact_AtomicSingletonRuns Va H seed B α Γ arg ty name ⟨Derivation.conjunctionRight seen⟩).1 checkedTerm
  exact ⟨run,strictWindowTypeMove Q ctx ty cod body (stored.map symm) formed⟩

#print axioms exact_LexicalNewestInstance
#print axioms exact_LexicalRetainedFreeInstance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalAtomInstanceProofV2
