module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaAuxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary z)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationAtomicTerms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1 (exact_OpenLexicalObservedType)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1 (exact_OpenLexicalMatrixAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaAuxProofV1
  (exact_OpenLexicalMatrixLambda exact_OpenLexicalMatrixAuxiliary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsProofV1
  (exact_OpenLexicalMatrixOrdinary exact_OpenLexicalMatrixNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedTargetsV2

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withCanonicalType (P : LexicalPrograms) (src dst raw out observed annotation : OTerm α)
    (typed : D B Γ (lexicalReport P src raw observed))
    (known : D B Γ (unary P.annotation annotation raw))
    (transport : D B Γ (lexicalReport P src raw annotation) → D B Γ (lexicalReport P dst out annotation)) :
    D B Γ (lexicalReport P dst out observed) := by
  have equal := exact_OpenLexicalObservedType P B α Γ src raw observed annotation typed known
  have initial := exact_OpenLexicalTypeTransport P B α Γ src raw observed annotation equal typed
  exact exact_OpenLexicalTypeTransport P B α Γ dst out annotation observed (equal.map symm) (transport initial)

set_option maxHeartbeats 890000 in
theorem exact_OpenLexicalMatrixPacked : OpenLexicalMatrixPacked := by
  intro s F Decl DA R TV HV C G push bound B α Γ tag arity fields input depth src dst ty parsed out P raw
    inLayout length prior context parse source observed
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at inLayout
  rcases inLayout with p | p | p | p | p | p | p
  all_goals obtain ⟨tagEq,arityEq⟩ := Prod.mk.inj p
  all_goals (have count := length.trans arityEq; clear length; subst tag; subst arity)
  · rcases fields with _ | ⟨t,_ | ⟨k,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    apply withCanonicalType P src dst (namedTerm 0 t k) out ty t source
      (exact_AnnotationAtomicTerms F Decl B α Γ t k).1
    intro typed
    exact (exact_OpenLexicalMatrixAtoms s F Decl DA R TV HV G B α Γ input depth src dst parsed out parse).1
      t k typed observed
  · rcases fields with _ | ⟨t,_ | ⟨i,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    apply withCanonicalType P src dst (namedTerm 1 t i) out ty t source
      (exact_AnnotationAtomicTerms F Decl B α Γ t i).2.1
    intro typed
    exact bound B α Γ input depth src dst t i parsed out context parse typed observed
  · rcases fields with _ | ⟨d,_ | ⟨q,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact exact_OpenLexicalMatrixLambda s F Decl DA R TV HV C G push B α Γ input depth src dst d q ty
      parsed out prior context parse source observed
  · rcases fields with _ | ⟨t,_ | ⟨x,xs⟩⟩
    all_goals try simp at count
    apply withCanonicalType P src dst (typeLeafTerm t) out ty t source
      (exact_AnnotationAtomicTerms F Decl B α Γ t z).2.2
    intro typed
    exact (exact_OpenLexicalMatrixAtoms s F Decl DA R TV HV G B α Γ input depth src dst parsed out parse).2.1
      t typed observed
  · rcases fields with _ | ⟨h,_ | ⟨a,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact exact_OpenLexicalMatrixOrdinary s F Decl DA R TV HV C G B α Γ input depth src dst h a ty parsed out
      prior context parse source observed
  · rcases fields with _ | ⟨h,_ | ⟨t,_ | ⟨m,_ | ⟨a,_ | ⟨b,_ | ⟨x,xs⟩⟩⟩⟩⟩⟩
    all_goals try simp at count
    exact exact_OpenLexicalMatrixNumbered s F Decl DA R TV HV C G B α Γ input depth src dst h t m a b ty
      parsed out prior context parse source observed
  · rcases fields with _ | ⟨d,_ | ⟨c,_ | ⟨f,_ | ⟨a,_ | ⟨x,xs⟩⟩⟩⟩⟩
    all_goals try simp at count
    exact exact_OpenLexicalMatrixAuxiliary s F Decl DA R TV HV C G B α Γ input depth src dst d c f a ty
      parsed out prior context parse source observed

#print axioms exact_OpenLexicalMatrixPacked

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedProofV1
