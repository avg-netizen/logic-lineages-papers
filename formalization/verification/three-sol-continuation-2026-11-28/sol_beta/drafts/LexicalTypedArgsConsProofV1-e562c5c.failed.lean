module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedArgsConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationListCons)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardArgCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1 (exact_OpenLexicalArgsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1 (exact_OpenLexicalTypedJoin)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1

set_option maxHeartbeats 650000 in
theorem exact_OpenLexicalTypedArgsCons : OpenLexicalTypedArgsCons := by
  intro s F Decl DA R TV HV B α Γ ctx head tail ty tys P A x y
  apply exact_OpenLexicalTypedJoin P A A B α Γ ctx head ty tail tys _ _ x y
  intro β j Δ _ _ hNeed tNeed joined _ h t join
  let Ann := annType F Decl
  let a := head.relabel j
  let b := tail.relabel j
  let c := ty.relabel j
  let e := tys.relabel j
  have valid := (exact_GuardArgCons Ann TV HV (constantOne 1) B β Δ a b).mpr
    (andIntro h.1 t.1)
  have admittedRaw := (exact_GuardArgCons Ann (conjunction TV (literalMember s.window.1))
    (conjunction HV (literalMember s.window.2)) (literalMember s.window.1) B β Δ a b).mpr
      (andIntro h.2.1 t.2.1)
  have annotation := exact_AnnotationListCons F Decl B β Δ a b c e h.2.2.1 t.2.2.1
  have req := (exact_OpenLexicalArgsCons R Ann (annArgs F Decl) DA B β Δ a b _ _ _
    h.2.2.2.1 t.2.2.2.1).mpr join
  simpa only [rawConsRename] using And.intro (And.intro valid (And.intro admittedRaw annotation)) req

#print axioms exact_OpenLexicalTypedArgsCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedArgsConsProofV1
