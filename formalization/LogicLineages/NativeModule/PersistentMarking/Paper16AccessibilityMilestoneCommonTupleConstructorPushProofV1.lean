module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorPushTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFreshProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFreshProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneDomainClosureProofV2

/-! The full admitted pushed-bound row on the actual constructor tuple.
The unresolved exchange observation and carrier typing remain explicit. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorPushProofV1

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHeadBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax zeroShiftGuard)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneDomainClosureProofV2 (exact_OriginalWindowDomain)
open Paper16AccessibilityMilestoneFreshApplicationTargetsV2 (FreshAddressCarrier)
open Paper16AccessibilityMilestoneCommonTupleConstructorFreshProofV1 (exact_ConstructorFreshTuple)
open Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundProofV1 (exact_CoherentAdmittedPushBound)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open Paper16AccessibilityMilestoneCommonTupleCoherentFreshProofV1 (exact_FreshCarrierOnCoherentFrontWindow)
open Paper16AccessibilityMilestoneCommonTupleConstructorPushTargetsV2

theorem exact_ConstructorPushTuple : ConstructorPushTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,each⟩ := exact_ConstructorFreshTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,oldLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,
    oldLeafFit,?_⟩
  intro X xFit
  obtain ⟨vaFit,uFit,coveredFit,sealedFit,wFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,placed,placedApp,A,rawFit,
    hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩ := each X xFit
  refine ⟨vaFit,uFit,coveredFit,sealedFit,wFit,lFit,reverse,ends,stable,selected,guards,
    fresh,headered,noGround,stored0,stored1,stored3,placed,placedApp,A,rawFit,
    hP,hTv,hCv,hRaw,hL,hI,hApp,hGuard,?_⟩
  intro c
  subst hTv
  let s := fixed S K
  let Pl := typedTermPrograms s F Decl DA R A.typeGuard HV
  let Tg := selectedBiAuxType s (finiteTypeProgram s A.typeGuard) A.typeGuard
  let base := coherentBase (lexicalFormer s F Decl DA R A.typeGuard HV) (lexicalBase Pl)
  let V := zeroShiftSyntax Pl.syntaxGuard A.typeGuard
  let baseM := namedMeasureBase (actualTermMeasure fallback)
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  let inner := boundFrontWindow Tg
    (lambdaClipWindow (atomTypeFront
      (lambdaFormationBase s (nullaryHeadBase (bottomFrontWindow Tg (lexicalBase Pl))) Tg)))
  have scalarEq : A.scalar = finiteScalar
      (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes (sourceWindow K)) := by
    rw [hI,hCv,hL]
  have codes : s.types = finiteCodes (sourceWindow K) := by
    simp only [s,fixed,finiteCodes,sourceWindow,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro τ _
    exact (exact_FormulaTypeCoding τ).symm
  refine ⟨(eachA c).1,(eachA c).2.1,(eachA c).2.2.1,(eachA c).2.2.2.1,(eachA c).2.2.2.2,?_⟩
  intro keeps typing seed head argument
  exact exact_CoherentAdmittedPushBound S K (sourceWindow K) A s X
    (lambdaClipWindow (atomTypeFront
      (lambdaFormationBase s (nullaryHeadBase (bottomFrontWindow Tg (lexicalBase Pl))) Tg)))
    seed F Decl DA R HV (zeroShiftGuard Pl.syntaxGuard) (actualTermMeasure fallback)
    head argument scalarEq hL codes guards selected keeps c typing

#print axioms exact_ConstructorPushTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorPushProofV1
