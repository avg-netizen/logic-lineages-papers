module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1 (exact_OpenStatAddressCapBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_FilteredLeastRawBound)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildHopProofV1 (exact_OpenContextChildHop)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelProofV1 (exact_OpenContextSingletonFuel)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildAddressProofV1 (exact_OpenStatChildAddress)
open Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1 (exact_OpenStatSelectedEndpoint)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapProofV1 (exact_OpenStatTypeCap)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenContextChildPathPacket : OpenContextChildPathPacket := by
  intro S K F Decl DA R TV HV fallback cv Base raw s Pl Tg base V baseM C Q E L finite i G path
    decl headers ends stable selected B α Γ ctx ty q w r cap W fuel goal
    validCtx validTy finiteTy listed left right held qSmall rSmall witnessSmall witnessCap pathCap use
  apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base finite ends stable selected
    B α Γ ctx ty q goal validCtx validTy finiteTy left
  intro β j Δ a keep first _
  have cv' := renameInto validCtx j Δ keep
  have tv' := renameInto validTy j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at cv' tv'
  have finite' := renameInto finiteTy j Δ keep
  rw [membershipRename] at finite'
  have right' := renameInto right j Δ keep
  rw [windowRename] at right'
  apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base finite ends stable selected
    B β Δ (ctx.relabel j) (ty.relabel j) (r.relabel j) (goal.relabel j) cv' tv' finite' right'
  intro γ k Ω b stay last destinationScalar
  let n := k ∘ j
  have all := keepThrough j k keep stay
  let c := ctx.relabel n
  let t := ty.relabel n
  let q' := q.relabel n
  let w' := w.relabel n
  let r' := r.relabel n
  let cp := cap.relabel n
  let capType := (numeral (statTypeCap K) : OrdinaryArithmetic.Term γ)
  have leftWindow := renameInto left n Ω all
  have rightWindow := renameInto right n Ω all
  simp only [windowRename] at leftWindow rightWindow
  have okCtx := renameInto validCtx n Ω all
  have okTy := renameInto validTy n Ω all
  simp only [unaryRename,sucRelabel,zRelabel] at okCtx okTy
  have inTypes := renameInto listed n Ω all
  rw [membershipRename] at inTypes
  have before := renameInto first k Ω stay
  simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at before
  simp only [Term.relabel_relabel] at last destinationScalar
  have src := exact_OpenStatChildAddress S K F Decl DA R TV HV fallback L decl headers
    (K.map encodeTy) B γ Ω c t q' (a.relabel k) inTypes leftWindow before
  have dst := exact_OpenStatChildAddress S K F Decl DA R TV HV fallback L decl headers
    (K.map encodeTy) B γ Ω c t r' b inTypes rightWindow last
  have rawStep := renameInto held n Ω all
  simp only [programRename,fiveInputsRename,
    sucRelabel,zRelabel] at rawStep
  have qBound := renameInto qSmall n Ω all
  have rBound := renameInto rSmall n Ω all
  have wBound := renameInto witnessSmall n Ω all
  simp only [orderRename,sucRelabel] at qBound rBound wBound
  have Wgraph := renameInto witnessCap n Ω all
  have Fgraph := renameInto pathCap n Ω all
  simp only [unaryRename] at Wgraph Fgraph
  have typeBound := exact_OpenStatTypeCap K B γ Ω t inTypes
  have chosenA := exact_FilteredLeastRawBound C Base s B γ Ω c t q' (a.relabel k) before
  have chosenB := exact_FilteredLeastRawBound C Base s B γ Ω c t r' b last
  have ltA := weakStrictTrans (a.relabel k) q' cp chosenA qBound
  have ltB := weakStrictTrans b r' cp chosenB rBound
  have capA := exact_OpenStatAddressCapBound B γ Ω c t (a.relabel k) cp capType typeBound
    (rightSuccessor (a.relabel k) cp ltA)
  have capB := exact_OpenStatAddressCapBound B γ Ω c t b cp capType typeBound (rightSuccessor b cp ltB)
  have hop := exact_OpenContextChildHop i cv TV raw L B γ Ω c t q' w' r' (a.relabel k) b
    okCtx okTy destinationScalar before last rawStep
  have fit := exact_OpenContextSingletonFuel C Base s B γ Ω c t q' w' r' b cp (W.relabel n) (fuel.relabel n)
    qBound rBound wBound last Wgraph Fgraph
  rw [formulaRelabelComposition]
  exact use γ n Ω (a.relabel k) b all ⟨src,dst,capA,capB,hop,fit⟩

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildPacketProofV1.exact_OpenContextChildPathPacket
