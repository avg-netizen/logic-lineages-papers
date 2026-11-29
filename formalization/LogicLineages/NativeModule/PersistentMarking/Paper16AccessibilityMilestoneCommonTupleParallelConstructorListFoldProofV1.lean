module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelConstructorListTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

/-! Frozen fold target SHA-256 `e147f33bc6d49a9ef0a27c647cd5bca02b7083a781b7da01a4147333865ed980`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleParallelConstructorListFoldProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open Paper16AccessibilityMilestoneCommonTupleConstructorListInductionScopeProofV1 (exact_ConstructorListFromStep)
open Paper16AccessibilityMilestoneCommonTupleConstructorListInductionTargetsV1 (ConstructorListStep listFoldFacts)
open Paper16AccessibilityMilestoneCommonTupleConstructorListStepProofV1 (exact_OpenActualConstructorListStep)
open Paper16AccessibilityMilestoneSharedExchangeParallelConstructorListTargetsV1 (OpenActualParallelConstructorListFold)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph

theorem exact_OpenActualParallelConstructorListFold : OpenActualParallelConstructorListFold := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U Pa Raw
    decl headers B α Γ numbered extras ctx parentTy head writtenTy stamp fixed key front left right args args'
    leftTypes rightTypes selected parentLeft parentRight before strict leftQ rightQ leftLexical rightLexical
    related leftEmission rightEmission source
  let tape : Fin 15 → OTerm α :=
    ![ctx,parentTy,head,writtenTy,stamp,fixed,key,front,left,right,args,args',leftTypes,rightTypes,selected]
  have step : ConstructorListStep Pa Q L Raw numbered extras :=
    exact_OpenActualConstructorListStep S K F Decl DA R TV HV fallback decl headers numbered extras
  have facts : D B Γ (listFoldFacts Pa Q L Raw numbered extras tape) :=
    andI before (andI strict (andI leftQ (andI rightQ (andI leftLexical (andI rightLexical
      (andI related (andI leftEmission (andI rightEmission source))))))))
  exact exact_ConstructorListFromStep Pa Q L Raw numbered extras step B α Γ tape facts

#print axioms exact_OpenActualParallelConstructorListFold

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleParallelConstructorListFoldProofV1
