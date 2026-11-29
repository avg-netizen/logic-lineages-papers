module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1 (nullaryResultBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)

def OpenFormedAtomBaseTape : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty parsed : OTerm α),
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (unary T (suc z) ty) →
    D B Γ (memberGraph (typesTerm s α) ty) →
    let base := nullaryResultBase s seed T
    (∀ (index : OTerm α),
      D B Γ (programGraph base (suc ty) ![ctx,namedTerm 0 ty index])) ∧
    (∀ (index : OTerm α), D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty]) →
      D B Γ (programGraph base (suc ty) ![ctx,namedTerm 1 ty index])) ∧
    D B Γ (programGraph base (suc ty) ![ctx,typeLeafTerm ty])

def OpenLexicalFormerAtoms : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty reported : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := nullaryResultBase s (lexicalBase P) Tg
    (∀ (bound : Bool) (index : OTerm α),
      let raw := namedTerm bound.toNat ty index
      D B Γ (lexicalReport P ctx raw reported) →
      D B Γ (programGraph base (suc reported) ![ctx,raw])) ∧
    (let raw := typeLeafTerm ty
     D B Γ (lexicalReport P ctx raw reported) →
     D B Γ (programGraph base (suc reported) ![ctx,raw]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomsTargetsV1
