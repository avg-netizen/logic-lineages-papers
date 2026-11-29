module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationLambdaTerm)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardLambda)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1

theorem exact_OpenLexicalStructuralLambda : OpenLexicalStructuralLambda := by
  intro s F Decl TV HV B α Γ dom body cod childAnn
  let Ann := annType F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  have syntaxLaw := exact_GuardLambda Ann TV HV (constantOne 1) B α Γ dom body cod childAnn
  have admissionLaw := exact_GuardLambda Ann (conjunction TV T) (conjunction HV H) T B α Γ dom body cod childAnn
  constructor
  · intro parent
    have childRaw := syntaxLaw.mp parent.1
    have childAdmitted := admissionLaw.mp parent.2.1
    exact ⟨⟨andLeft childAdmitted,andLeft (andRight childAdmitted)⟩,
      andRight (andRight childRaw),andRight (andRight childAdmitted),childAnn⟩
  · rintro ⟨⟨domLive,arrLive⟩,childRaw,childAdmitted,_⟩
    obtain ⟨domChecks⟩ := conjunctionRecover TV T ![dom] domLive
    have domRaw := Derivation.conjunctionLeft domChecks
    exact ⟨syntaxLaw.mpr (andIntro ⟨domRaw⟩ (andIntro (oneConstantValue ![rawCons dom cod]) childRaw)),
      admissionLaw.mpr (andIntro domLive (andIntro arrLive childAdmitted)),
      exact_AnnotationLambdaTerm F Decl B α Γ dom body cod childAnn⟩

#print axioms exact_OpenLexicalStructuralLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1
