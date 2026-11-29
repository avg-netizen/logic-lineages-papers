module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBetaInstallationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda singletonLambdaDispatch)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralSingletonBetaInstallationProof (exact_OpenZeroDepthInstance)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof
  (exact_OpenSingletonRetainFree exact_OpenSingletonRetainBottom)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (exact_OpenSingletonBoundAtZero)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenSingletonBoundAboveDepth)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1

attribute [local irreducible] programGraph

theorem exact_AtomicSingletonRuns : AtomicSingletonRuns := by
  intro V H seed B α Γ choice ty n U inserted
  let shift := shiftHitLiterals V H
  let fallback := singletonLambdaDispatch (singletonBound V shift seed)
  have same : U = zeroDepthInstance (singletonBound V shift fallback) := rfl
  rw [same]
  refine ⟨?_,?_,?_,?_⟩
  · intro valid
    apply exact_OpenZeroDepthInstance
    unfold singletonBound
    exact exact_OpenSingletonRetainFree V _ choice z ty n inserted valid
  · intro valid
    apply exact_OpenZeroDepthInstance
    unfold singletonBound
    exact exact_OpenSingletonRetainBottom V _ choice z ty inserted valid
  · intro valid
    exact exact_OpenZeroDepthInstance _ choice (boundTerm ty z) (suc choice)
      (exact_OpenSingletonBoundAtZero V shift fallback choice ty inserted valid)
  · intro valid
    exact exact_OpenZeroDepthInstance _ choice (boundTerm ty (suc n)) (suc (boundTerm ty n))
      (exact_OpenSingletonBoundAboveDepth V shift fallback choice z ty n inserted valid
        (zeroBelowSuccessor n))

theorem exact_AtomicBetaRootCollapse : AtomicBetaRootCollapse := by
  intro V H seed L B α Γ ctx ty x y left right a b U bot bound
    botOk boundOk first second leastA leastB addrX addrY
  obtain ⟨_,keepBottom,hitZero,_⟩ := exact_AtomicSingletonRuns V H seed B α Γ bot ty z botOk
  have leftLiteral : D B Γ (programGraph U (suc bot) ![bot,bound]) := hitZero boundOk
  have rightLiteral : D B Γ (programGraph U (suc bot) ![bot,bot]) := keepBottom botOk
  obtain ⟨leftEq⟩ := valueUnique U (suc left) (suc bot) ![bot,bound] first leftLiteral
  obtain ⟨rightEq⟩ := valueUnique U (suc bot) (suc right) ![bot,bot] rightLiteral second
  have same : D B Γ (eqn left right) := ⟨cancelSuc (trans leftEq rightEq)⟩
  have leftAtRight : D B Γ (programGraph L (suc a) ![ctx,ty,right]) := by
    unfold programGraph at leastA ⊢
    apply graphInputTransport B α 3 Γ (OrdinaryArithmetic.graphFormula L)
      (suc a) ![ctx,ty,left] ![ctx,ty,right] _ leastA
    intro i
    rw [onEquality]
    exact Fin.cases (show D B Γ (eqn ctx ctx) from ⟨refl ctx⟩)
      (Fin.cases (show D B Γ (eqn ty ty) from ⟨refl ty⟩)
        (Fin.cases same (fun k => Fin.elim0 k))) i
  obtain ⟨selected⟩ := valueUnique L (suc b) (suc a) ![ctx,ty,right] leastB leftAtRight
  obtain ⟨xEq⟩ := rebuildAddress x ctx ty a ctx ty a addrX
    ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl a⟩
  obtain ⟨yEq⟩ := rebuildAddress y ctx ty b ctx ty a addrY
    ⟨refl ctx⟩ ⟨refl ty⟩ ⟨cancelSuc selected⟩
  exact ⟨trans yEq (symm xEq)⟩

#print axioms exact_AtomicSingletonRuns
#print axioms exact_AtomicBetaRootCollapse

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1
