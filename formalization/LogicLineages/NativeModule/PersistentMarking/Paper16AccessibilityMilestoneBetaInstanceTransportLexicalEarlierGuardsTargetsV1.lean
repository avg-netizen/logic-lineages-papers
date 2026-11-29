module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalFactoredAuxOwnCoverTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt refitGuard)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)

def OpenLexicalFiniteMember : Prop :=
  ∀ (codes : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
    D B Γ (unary (literalMember codes) (suc z) ty) ↔ D B Γ (literalMembership codes ty)

structure EarlierTypeReports (s : Settings) (TV : Program 1) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (ty : OTerm α) : Prop where
  windowMember : D B Γ (literalMembership s.window.1 ty)
  grammarMember : D B Γ (memberGraph (typesTerm s α) ty)
  grammarGuard : D B Γ (unary (grammarTypeAt s) (suc z) ty)
  primary : D B Γ (unary (selectedBiAuxType s (finiteTypeProgram s TV) TV) (suc z) ty)
  earlier : D B Γ (unary (refitGuard s (selectedBiAuxType s (finiteTypeProgram s TV) TV)) (suc z) ty)

def OpenLexicalEarlierTypeReports : Prop :=
  ∀ (s : Settings), GrammarTypeInclusion s →
  ∀ (TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
    D B Γ (unary TV (suc z) ty) →
    D B Γ (unary (literalMember s.window.1) (suc z) ty) →
    EarlierTypeReports s TV B Γ ty

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsTargetsV1
