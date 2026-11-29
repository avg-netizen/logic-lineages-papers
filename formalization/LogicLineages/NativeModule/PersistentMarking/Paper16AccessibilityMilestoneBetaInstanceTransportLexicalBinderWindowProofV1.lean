module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderHoldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderHoldsProofV1 (exact_OpenLexicalBinderHolds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextPush)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1

theorem exact_OpenLexicalBinderWindow : OpenLexicalBinderWindow := by
  intro B α Γ V Ann Adm Req ctx binder raw ty parsed old need valid admittedRaw anno req parse discharge hold
  let goal := lexicalWindowReport V Ann Adm Req (rawCons binder ctx) raw ty
  have holdsInPushed := (exact_OpenLexicalBinderHolds B α Γ old binder ctx need discharge).2 hold
  apply exact_ParsedContextPush B α Γ binder ctx parsed goal parse
  intro β j Δ extended keep parserRun
  have valid' := renameInto valid j Δ keep
  have admitted' := renameInto admittedRaw j Δ keep
  have anno' := renameInto anno j Δ keep
  have req' := renameInto req j Δ keep
  have holds' := renameInto holdsInPushed j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at valid' admitted' anno' req'
  simp only [requirementsHold,graph2Rename,rawConsRename,sucRelabel,zRelabel] at holds'
  simp only [goal,lexicalWindowReport,graph2Rename,rawConsRename,sucRelabel]
  exact exact_OpenLexicalIntrinsicIntro B β Δ V Ann Adm Req
    (rawCons (binder.relabel j) (ctx.relabel j)) (raw.relabel j) (ty.relabel j) extended
    (old.relabel j) ⟨valid',admitted',anno',req',parserRun,holds'⟩

#print axioms exact_OpenLexicalBinderWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowProofV1
