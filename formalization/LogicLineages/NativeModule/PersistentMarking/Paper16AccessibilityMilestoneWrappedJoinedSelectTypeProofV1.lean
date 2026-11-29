module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 43c5dae891ccbcfd22ccacf2870465ba4295d62f1814201f0e01d8ccabcbc368. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1 (exact_CoherentJoinedWindowFiniteType)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHeadBase)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenCommonSelectChosenType : OpenCommonSelectChosenType := by
  intro S K F Decl DA R TV HV fallback s Pl V baseM Q headers B α Γ ctx ty selected typed
  let T := selectedBiAuxType s (finiteTypeProgram s TV) TV
  let seed := nullaryHeadBase (bottomFrontWindow T (lexicalBase Pl))
  let base := variableFrontWindow T (boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaFormationBase s seed T))))
  have member := exact_CoherentJoinedWindowFiniteType s base (lexicalBase Pl) (finiteTypeProgram s TV) V TV baseM
    B α Γ ctx ty selected typed
  have lexical := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
    (lexicalFormer s F Decl DA R TV HV) (exact_UnitAuxSyntaxHeaders V TV headers) B α Γ ctx ty selected typed
  have typeRead : D B Γ (unary (annType F Decl) ty selected) := by
    apply exact_OpenLexicalIntrinsicCases B α Γ Pl.syntaxGuard Pl.annotation Pl.admission Pl.requirements
      ctx selected ty _ lexical
    intro β j Δ _ _ _ fields
    rw [unaryRename]
    exact fields.2.2.1
  exact ⟨typeRead,(exact_OpenLexicalFiniteMember (K.map encodeTy) B α Γ ty).mpr member⟩

#print axioms exact_OpenCommonSelectChosenType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
