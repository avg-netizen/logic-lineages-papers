module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSettingsGrammarGuardOpenProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalSettingsGrammarGuardOpenProof (exact_OpenSettingsRefitGuardReports)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationAtomicTerms)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (literalMember structuralSyntax structuralAdmission)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardAtoms)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
  (exact_OpenLexicalRetainedAtomRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
  (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
  (exact_LexicalRequirementsNil)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (selectedTermRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1 (exact_OpenLexicalBoundSlot)
open Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1

attribute [local irreducible] programGraph

theorem exact_LexicalBoundLeaf : LexicalBoundLeaf := by
  intro s F Decl DA R TV HV B α Γ ctx ty name parsed parse marked slot
  let Ann := annType F Decl
  let T := finiteTypeProgram s TV
  let Win := literalMember s.window.1
  obtain ⟨guarded⟩ := conjunctionRecover (refitGuard s T) TV ![ty] marked
  obtain ⟨reports⟩ := exact_OpenSettingsRefitGuardReports s T B α Γ ty
  have accepted := Derivation.implicationElimination (Derivation.conjunctionLeft reports)
    (Derivation.conjunctionLeft guarded)
  have finiteType : Nonempty (Derivation B Γ (unary T (suc z) ty)) :=
    ⟨Derivation.conjunctionLeft accepted⟩
  have tvOK : Nonempty (Derivation B Γ (unary TV (suc z) ty)) :=
    ⟨Derivation.conjunctionRight guarded⟩
  have valid := (exact_GuardAtoms Ann TV HV (constantOne 1) B α Γ ty name).2.1.mpr tvOK
  have admitted := (exact_GuardAtoms Ann T (conjunction HV (literalMember s.window.2))
    Win B α Γ ty name).2.1.mpr finiteType
  have annotated := (exact_AnnotationAtomicTerms F Decl B α Γ ty name).2.1
  have leaf := (exact_OpenLexicalBoundSlot R (structuralSyntax Ann TV HV) Ann
    (structuralAdmission s Ann TV HV) (annArgs F Decl) DA B α Γ ctx ty name parsed
    ⟨valid,admitted,annotated⟩ parse).mpr slot
  have tape : (Fin.cons ctx (Fin.cons
      (NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 1 ty name) Fin.elim0) :
      Fin 2 → OTerm α) = ![ctx,NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 1 ty name] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  change Nonempty (Derivation B Γ (programGraph _ (suc ty) (Fin.cons ctx (Fin.cons _ Fin.elim0)))) at leaf
  rw [tape] at leaf
  exact leaf

#print axioms exact_LexicalBoundLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafProofV1
