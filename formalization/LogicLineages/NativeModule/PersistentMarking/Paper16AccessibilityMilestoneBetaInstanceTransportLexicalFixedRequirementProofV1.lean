module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
  (requirementCheck requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalFixedRequirement : OpenLexicalFixedRequirement := by
  intro V Ann Adm Req B α Γ ctx raw ty parsed need stat parse fixed
  constructor
  · intro proof
    apply exact_OpenLexicalIntrinsicCases B α Γ V Ann Adm Req ctx raw ty
      (requirementsHold need ctx) proof
    intro β j Δ _ observed keep reports
    have known := renameInto fixed j Δ keep
    simp only [unaryRename,sucRelabel] at known
    have same := (valueUnique Req (suc observed) (suc (need.relabel j)) ![raw.relabel j]
      reports.2.2.2.1 known).map cancelSuc
    simp only [requirementsHold,graph2Rename,sucRelabel,zRelabel]
    exact headTransport requirementCheck _ observed (need.relabel j) ![ctx.relabel j]
      same reports.2.2.2.2.2
  · intro read
    obtain ⟨valid,admittedRaw,annotation⟩ := stat
    exact exact_OpenLexicalIntrinsicIntro B α Γ V Ann Adm Req ctx raw ty parsed need
      ⟨valid,admittedRaw,annotation,fixed,parse,read⟩

#print axioms exact_OpenLexicalFixedRequirement

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementProofV1
