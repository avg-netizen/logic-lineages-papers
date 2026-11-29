module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The beta image least comparison, with the exact singleton matrix
transfer isolated. Frozen target SHA-256
`f3f51092e64f4f18c7ba33587d7d7ef8946bd7ca7e670a1a08f51193cf32564b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
  (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1 (exact_OpenLexicalFrameImageEdge)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1 (exact_LexicalStackFrameIntro)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
  (exact_OpenJoinedStructuralFilteredLeast)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1
  (exact_CheckedFrameNil exact_CheckedFramePush)

attribute [local irreducible] programGraph

theorem exact_OpenInstalledBetaImageSingletonOfBound
    (bound : OpenSingletonStackBoundTransfer) (matrix : OpenSingletonMatrixTransfer) :
    OpenInstalledBetaImageSingleton := by
  intro Va headers B α Γ dom address arg q image H U picked valid bet
  exact matrix (boundInstance H) (stackMatrixBound H) B α Γ arg (betaStackEntries dom address)
    z q (suc image) (bound Va headers B α Γ dom address arg picked valid)
    (exact_OpenInstalledMatrixPositive Va _ headers B α Γ arg q image bet)

set_option maxHeartbeats 750000 in
theorem exact_OpenInstalledBetaImageLeastOfSingleton (singleton : OpenInstalledBetaImageSingleton) :
    OpenInstalledBetaImageLeast := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx parsed dom cod address arg a b left right selected
    parse scalar addr picked valid typedA typedB edge leftBeta rightBeta old
  let entries := betaStackEntries dom address
  let src := rawCons dom ctx
  have frame := exact_CheckedFramePush i B α Γ ctx ctx z dom address arg scalar addr
    (exact_CheckedFrameNil i B α Γ ctx)
  have context := exact_LexicalStackFrameIntro i B α Γ entries src ctx frame
  have headersVa := exact_UnitAuxSyntaxHeaders V TV headers
  have leftMatrix := singleton Va headersVa B α Γ dom address arg a left picked valid leftBeta
  have rightMatrix := singleton Va headersVa B α Γ dom address arg b right picked valid rightBeta
  have relation := exact_OpenLexicalFrameImageEdge S K F Decl DA R TV HV fallback decl headers
    B α Γ entries z src ctx cod a b left right parsed context parse edge leftMatrix rightMatrix
  let equal := eqn left right
  let exchanged := acceptEdge E ctx cod left right
  have extend (A : Formula α) := old.map (Derivation.weakening (fun φ member =>
    List.mem_cons_of_mem (a := A) member))
  have whenEqual := inputsTransport L (suc selected) ![ctx,cod,left] ![ctx,cod,right]
    (fun k => Fin.cases ⟨refl ctx⟩
      (Fin.cases ⟨refl cod⟩
        (Fin.cases ⟨Derivation.hypothesis (Γ := equal :: Γ) List.mem_cons_self⟩ Fin.elim0)) k)
    (extend equal)
  have whenExchange := exact_OpenJoinedStructuralFilteredLeast s Pex base Tg V TV fallback
    B α (exchanged :: Γ) ctx cod left right selected
    ⟨Derivation.hypothesis List.mem_cons_self⟩ (extend exchanged)
  obtain ⟨disj⟩ := relation
  obtain ⟨same⟩ := whenEqual
  obtain ⟨different⟩ := whenExchange
  exact ⟨disjunctionElimination disj (.implicationIntroduction same) (.implicationIntroduction different)⟩

#print axioms exact_OpenInstalledBetaImageSingletonOfBound
#print axioms exact_OpenInstalledBetaImageLeastOfSingleton

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaLeastProofV1
