module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneWrappedJoinedContextActualChildTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketProofV1 (exact_OpenContextChildPathPacket)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1 (exact_OpenContextChildTypeCodes)

attribute [local irreducible] programGraph

theorem exact_OpenActualContextChildPath : OpenActualContextChildPath := by
  intro S K F Decl DA R TV HV fallback Base A c s Pl Tg V baseM C Q E L G B
    leastEq typeEq scalarEq decl headers ranks ends stable selected replace α Γ ctx ty q incoming r cap W fuel goal
    validCtx left right held qSmall rSmall wrapped budget use
  let i := finiteScalar (addressScalar A.contextGuard TV Q L) (finiteCodes (sourceWindow K))
  let path := addressPositive A.contextGuard TV (rawWithTarget i A.contextGuard TV A.raw L) L
  have pathEq : A.path = path := by
    simp only [InstalledWindow.path,path,i,leastEq,typeEq,scalarEq]
  apply replace α Γ ctx ty q incoming r cap W goal left right held qSmall rSmall wrapped
  intro β j Δ fresh keep accepted size
  have ctxOK := renameInto validCtx j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at ctxOK
  have first := renameInto left j Δ keep
  have last := renameInto right j Δ keep
  simp only [windowRename] at first last
  have sourceBound := renameInto qSmall j Δ keep
  have targetBound := renameInto rSmall j Δ keep
  simp only [orderRename] at sourceBound targetBound
  have witnessCap := renameInto wrapped j Δ keep
  have pathCap := renameInto budget j Δ keep
  simp only [unaryRename] at witnessCap pathCap
  obtain ⟨listed,finite,typeOK⟩ := exact_OpenContextChildTypeCodes S K F Decl DA R TV HV fallback headers ranks
    B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) first
  apply exact_OpenContextChildPathPacket S K F Decl DA R TV HV fallback A.contextGuard Base A.raw
    decl headers ends stable selected B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) fresh
    (r.relabel j) (cap.relabel j) (W.relabel j) (fuel.relabel j) (goal.relabel j)
    ctxOK typeOK finite listed first last accepted sourceBound targetBound size witnessCap pathCap
  intro γ k Ω a b stay packet
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω (fresh.relabel k) a b (keepThrough j k keep stay)
    (by simpa only [pathEq,path,i,Term.relabel_relabel] using packet)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualChildProofV1.exact_OpenActualContextChildPath
