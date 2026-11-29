module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1

/-! Supply the actual finite-window membership and preserve the original
coherent structural shape. Target SHA-256
`4b3fa39b36ece6f846194ff7512d711d66d02a1c67f0db41034890582e929b62`. -/
public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeProofV1

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase)
open Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowProofV1 (exact_CoherentJoinedWindowFiniteType)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1 (exact_FixedTypeCodeList)
open Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeProofV1 (exact_JoinedRawDepthShape)
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1 (JoinedWindowFiniteMembership)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHeadBase)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

theorem exact_ActualCoherentStructuralShape : ActualCoherentStructuralShape := by
  intro S K A F Decl DA R TV HV fallback X s Pl Tg base V baseM C Q Base L
    typeEq contextEq leastEq scalarEq transport selected guards stored0 stored1 stored3
  subst TV
  let T := finiteTypeProgram s A.typeGuard
  let lexical := lexicalBase Pl
  let seed := nullaryHeadBase (bottomFrontWindow Tg lexical)
  let formed := variableFrontWindow Tg
    (boundFrontWindow Tg (lambdaClipWindow (atomTypeFront (lambdaFormationBase s seed Tg))))
  have finite : JoinedWindowFiniteMembership s Q := by
    intro B α Γ ctx ty raw lookup
    exact exact_CoherentJoinedWindowFiniteType s formed lexical T V A.typeGuard baseM
      B α Γ ctx ty raw lookup
  have scalar : A.scalar = finiteScalar
      (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes (sourceWindow K)) := by
    rw [contextEq, leastEq]
    exact scalarEq
  exact exact_JoinedRawDepthShape S K (sourceWindow K) A s X base T V baseM scalar leastEq
    transport selected guards (exact_FixedTypeCodeList S K) finite stored0 stored1 stored3

#print axioms exact_ActualCoherentStructuralShape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualStructuralShapeProofV1
