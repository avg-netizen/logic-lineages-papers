module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverTypeLeavesOpenDataProof (termRename)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationAtomicTerms)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardAtoms)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1 (exact_OpenLexicalBoundSlot)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalEarlierTypeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsProofV1
  (exact_OpenEarlierNamedWindow exact_OpenEarlierTypeLeafWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 910000 in
theorem exact_OpenEarlierTypedAtoms : OpenEarlierTypedAtoms := by
  intro s inside F Decl DA R TV HV B α Γ ctx ty reported P Q
  let Ann := annType F Decl
  let Win := literalMember s.window.1
  let Ty := conjunction TV Win
  let Hd := conjunction HV (literalMember s.window.2)
  let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
  refine ⟨?_,?_⟩
  · intro bound i typed
    let raw := namedTerm bound.toNat ty i
    let goal := windowAt Q ctx reported raw
    apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
      ctx raw reported goal typed
    intro β j Δ parsed _ keep data
    let x := ctx.relabel j
    let t := ty.relabel j
    let k := i.relabel j
    let r := namedTerm bound.toNat t k
    let y := reported.relabel j
    have original := renameInto typed j Δ keep
    simp only [lexicalReportRename,namedRename] at original
    have known := exact_AnnotationAtomicTerms F Decl B β Δ t k
    have checks := exact_GuardAtoms Ann Ty Hd Win B β Δ t k
    have knownType : D B Δ (unary Ann t r) := by
      cases bound
      · exact known.1
      · exact known.2.1
    have marked : D B Δ (unary Ty
        (suc z) t) := by
      have admitted := data.2.1
      simp only [raw,namedRename] at admitted
      cases bound
      · exact checks.1.mp admitted
      · exact checks.2.1.mp admitted
    obtain ⟨both⟩ := conjunctionRecover TV Win ![t] marked
    have guards := exact_OpenLexicalEarlierTypeReports s inside TV B β Δ t
      ⟨Derivation.conjunctionLeft both⟩ ⟨Derivation.conjunctionRight both⟩
    have seen := data.2.2.1
    simp only [raw,namedRename] at seen
    have equal := valueUnique Ann y t ![r] seen knownType
    have canonical := exact_OpenLexicalTypeTransport P B β Δ x r y t equal original
    have slot (positive : bound = true) : D B Δ (programGraph slotCheck
        (suc z) ![k,x,t]) := by
      subst bound
      have good := data.1
      have admitted := data.2.1
      simp only [raw,namedRename] at good admitted
      exact (exact_OpenLexicalBoundSlot R P.syntaxGuard Ann P.admission (annArgs F Decl) DA
        B β Δ x t k parsed ⟨good,admitted,knownType⟩ data.2.2.2.2.1).mp canonical
    have result : D B Δ (windowAt Q x t r) :=
      exact_OpenEarlierNamedWindow s (lexicalBase P) Tg bound B β Δ x t k canonical
        guards.grammarGuard slot
    simp only [goal,raw,windowRename,namedRename]
    exact strictWindowTypeMove Q x t y r (equal.map symm) result
  · intro typed
    let raw := typeLeafTerm ty
    let goal := windowAt Q ctx reported raw
    apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
      ctx raw reported goal typed
    intro β j Δ parsed _ _ data
    let x := ctx.relabel j
    let t := ty.relabel j
    let r := typeLeafTerm t
    let y := reported.relabel j
    have marked := data.2.1
    have seen := data.2.2.1
    simp only [raw,termRename] at marked seen
    have knownType := (exact_AnnotationAtomicTerms F Decl B β Δ t
      z).2.2
    have equal := valueUnique Ann y t ![r] seen knownType
    obtain ⟨both⟩ := conjunctionRecover TV Win ![t]
      ((exact_GuardAtoms Ann Ty Hd Win B β Δ t z).2.2.mp marked)
    have guards := exact_OpenLexicalEarlierTypeReports s inside TV B β Δ t
      ⟨Derivation.conjunctionLeft both⟩ ⟨Derivation.conjunctionRight both⟩
    have result : D B Δ (windowAt Q x t r) :=
      exact_OpenEarlierTypeLeafWindow s (lexicalBase P) Tg B β Δ x t parsed
        data.2.2.2.2.1 guards.primary guards.grammarGuard
    simp only [goal,raw,windowRename,termRename]
    exact strictWindowTypeMove Q x t y r (equal.map symm) result

#print axioms exact_OpenEarlierTypedAtoms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierTypedAtomsProofV1
