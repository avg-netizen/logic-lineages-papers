module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target 1b94bdbbe937303378eb3e14b0cf8f33de46e4b165c2067c702b2059d43da972. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1 (entriesBelowRename)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
  (exact_OpenWrappedPackedFuel exact_OpenWrappedFuelFloor)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount witnessWraps)
open Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1 (StatPartFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelProofV1 (exact_OpenContextRepackFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPart statReplayPayload)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weakenInto {Δ : List (Formula α)} {goal : Formula α}
    (keep : ∀ f ∈ Γ, f ∈ Δ) (held : D B Γ goal) : D B Δ goal :=
  held.map (Derivation.weakening keep)

private theorem maximumCases (a b : OTerm α) (goal : Formula α)
    (use : ∀ (Δ : List (Formula α)) (up : OTerm α),
      (∀ f ∈ Γ, f ∈ Δ) → (up = a ∨ up = b) →
      D B Δ (ltF a (suc up)) → D B Δ (ltF b (suc up)) → D B Δ goal) :
    D B Γ goal := by
  apply formulaCases (ltF a b) goal
  · exact use _ b (fun _ mem => List.mem_cons_of_mem _ mem) (Or.inr rfl)
      (rightSuccessor a b ⟨Derivation.hypothesis List.mem_cons_self⟩) ⟨equalToNext (refl b)⟩
  · exact use _ a (fun _ mem => List.mem_cons_of_mem _ mem) (Or.inl rfl)
      ⟨equalToNext (refl a)⟩ (notLessWeak a b ⟨Derivation.hypothesis List.mem_cons_self⟩)

private theorem successorCountRename {β : Type} (steps : Nat) (x : OTerm α) (j : α → β) :
    (successorCount steps x).relabel j = successorCount steps (x.relabel j) := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [successorCount,sucRelabel,ih]

private theorem moveRepacking {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (code raw : OTerm α)
    (held : D B Γ (repackGraph raw code)) : D B Δ (repackGraph (raw.relabel j) (code.relabel j)) := by
  have moved := renameInto held j Δ keep
  change D B Δ ((unary repack raw code).relabel j) at moved
  rw [unaryRename] at moved
  exact moved

private theorem repackAt (code count cap raw common bound : OTerm α)
    (entries : D B Γ (entriesBelow code cap)) (counted : D B Γ (unary poolLength count code))
    (repacked : D B Γ (repackGraph raw code)) (lower : D B Γ (ltF count (suc common)))
    (major : D B Γ (programGraph wrappedFuelLoop bound ![common,cap])) :
    D B Γ (ltF raw (suc bound)) := by
  apply programCases wrappedFuelLoop ![count,cap] (ltF raw (suc bound))
  intro β j Δ small keep report
  rw [orderRename,sucRelabel]
  rw [binaryInputsRename] at report
  have e := renameInto entries j Δ keep
  rw [entriesBelowRename] at e
  have c := renameInto counted j Δ keep
  rw [unaryRename] at c
  have limit := renameInto lower j Δ keep
  rw [orderRename,sucRelabel] at limit
  have large := renameInto major j Δ keep
  rw [programRename,binaryInputsRename] at large
  have first := exact_OpenContextRepackFuel B β Δ (code.relabel j) (count.relabel j) (cap.relabel j)
    (raw.relabel j) small e c (moveRepacking j Δ keep code raw repacked) report
  have last := exact_OpenStatWrappedFuelCountWeak B β Δ (count.relabel j) (common.relabel j)
    (cap.relabel j) small (bound.relabel j) limit report large
  exact weakTrans _ _ _ first last

private theorem packing (kept removed added common cap prior : OTerm α)
    (report : D B Γ (programGraph wrappedFuelLoop prior ![common,cap]))
    (tag : D B Γ (ltF (numeral 4) (suc cap)))
    (keptBound : D B Γ (ltF kept (suc prior)))
    (removedBound : D B Γ (ltF removed (suc prior)))
    (addedBound : D B Γ (ltF added (suc prior))) :
    D B Γ (programGraph wrappedFuelLoop (witnessWraps 8 prior) ![successorCount 8 common,cap] ⊓
      ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc (witnessWraps 8 prior))) := by
  have part := exact_OpenWrappedPackedFuel B α Γ [kept,removed,added] z common cap prior report
    ⟨zeroLessSuccessor prior⟩ (by
      intro x member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · exact keptBound
      · exact removedBound
      · exact addedBound)
  let middle := witnessWraps 4 prior
  let m := successorCount 4 common
  let p := statReplayPart kept removed added
  have partReport : D B Γ (programGraph wrappedFuelLoop middle ![m,cap]) := andL part
  have partBound : D B Γ (ltF p (suc middle)) := andR part
  have tagBound := weakTrans (numeral 4) cap middle tag
    (exact_OpenWrappedFuelFloor B α Γ m cap middle partReport)
  have payload := exact_OpenWrappedPackedFuel B α Γ [p] (numeral 4) m cap middle partReport tagBound
    (by intro x member; simp only [List.mem_singleton] at member; subst x; exact partBound)
  let payloadBound := witnessWraps 2 middle
  let m' := successorCount 2 m
  let tape := statReplayPayload kept removed added
  have payloadReport : D B Γ (programGraph wrappedFuelLoop payloadBound ![m',cap]) := andL payload
  have payloadSmall : D B Γ (ltF tape (suc payloadBound)) := andR payload
  exact exact_OpenWrappedPackedFuel B α Γ [tape] z m' cap payloadBound payloadReport
    ⟨zeroLessSuccessor payloadBound⟩
    (by intro x member; simp only [List.mem_singleton] at member; subst x; exact payloadSmall)

private theorem atMaximum
    (ks rs ads nk nr na kept removed added common n cap bound : OTerm α)
    (k : StatPartFuel B Γ ks nk kept n cap) (r : StatPartFuel B Γ rs nr removed n cap)
    (a : StatPartFuel B Γ ads na added n cap)
    (kc : D B Γ (unary poolLength nk ks)) (rc : D B Γ (unary poolLength nr rs))
    (ac : D B Γ (unary poolLength na ads))
    (kb : D B Γ (ltF nk (suc common))) (rb : D B Γ (ltF nr (suc common)))
    (ab : D B Γ (ltF na (suc common))) (space : D B Γ (ltF (successorCount 8 common) (suc n)))
    (tag : D B Γ (ltF (numeral 4) (suc cap)))
    (funds : D B Γ (programGraph wrappedFuelLoop bound ![n,cap])) :
    D B Γ (ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound)) := by
  let goal := ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound)
  apply programCases wrappedFuelLoop ![common,cap] goal
  intro β j Δ fuel keep here
  rw [binaryInputsRename] at here
  have entries (code : OTerm α) (p : D B Γ (entriesBelow code cap)) :
      D B Δ (entriesBelow (code.relabel j) (cap.relabel j)) := by
    have moved := renameInto p j Δ keep
    rwa [entriesBelowRename] at moved
  have counted (code len : OTerm α) (p : D B Γ (unary poolLength len code)) :
      D B Δ (unary poolLength (len.relabel j) (code.relabel j)) := by
    have moved := renameInto p j Δ keep
    rwa [unaryRename] at moved
  have below (size : OTerm α) (p : D B Γ (ltF size (suc common))) :
      D B Δ (ltF (size.relabel j) (suc (common.relabel j))) := by
    have moved := renameInto p j Δ keep
    rwa [orderRename,sucRelabel] at moved
  let C := cap.relabel j
  let N := common.relabel j
  have smallK := repackAt (ks.relabel j) (nk.relabel j) C (kept.relabel j) N fuel
    (entries ks k.entries) (counted ks nk kc) (moveRepacking j Δ keep ks kept k.repack) (below nk kb) here
  have smallR := repackAt (rs.relabel j) (nr.relabel j) C (removed.relabel j) N fuel
    (entries rs r.entries) (counted rs nr rc) (moveRepacking j Δ keep rs removed r.repack) (below nr rb) here
  have smallA := repackAt (ads.relabel j) (na.relabel j) C (added.relabel j) N fuel
    (entries ads a.entries) (counted ads na ac) (moveRepacking j Δ keep ads added a.repack) (below na ab) here
  have tag' := renameInto tag j Δ keep
  rw [orderRename,sucRelabel,numeralRename] at tag'
  have packed := packing (kept.relabel j) (removed.relabel j) (added.relabel j) N C fuel here
    tag' smallK smallR smallA
  have budget := renameInto space j Δ keep
  rw [orderRename,sucRelabel,successorCountRename] at budget
  have full := renameInto funds j Δ keep
  rw [programRename,binaryInputsRename] at full
  have next := exact_OpenStatWrappedFuelCountWeak B β Δ (successorCount 8 N) (n.relabel j) C
    (witnessWraps 8 fuel) (bound.relabel j) budget (andL packed) full
  simp only [goal,orderRename,sucRelabel,rootWitnessTerm,statReplayPayload,statReplayPart,packedBody,
    rawConsRename,numeralRename,zRelabel]
  exact weakTrans _ _ _ (andR packed) next

theorem exact_OpenContextStatWitnessFuel : OpenContextStatWitnessFuel := by
  intro B α Γ ks rs ads nk nr na kept removed added n cap bound k r a kc rc ac tag report
  let goal := ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound)
  apply maximumCases nk nr goal
  intro Δ first keep firstFrom lo hi
  have nextGap : D B Δ (ltF (successorCount 8 first) (suc n)) := by
    obtain rfl | rfl := firstFrom
    · exact weakenInto keep k.leavesPackingSteps
    · exact weakenInto keep r.leavesPackingSteps
  apply maximumCases first na goal
  intro Ω latest stay latestFrom belowLeft belowRight
  have carry : ∀ f ∈ Γ, f ∈ Ω := fun f mem => stay f (keep f mem)
  have limit : D B Ω (ltF (successorCount 8 latest) (suc n)) := by
    obtain rfl | rfl := latestFrom
    · exact weakenInto stay nextGap
    · exact weakenInto carry a.leavesPackingSteps
  have movePart (code count raw : OTerm α) (news : StatPartFuel B Γ code count raw n cap) :
      StatPartFuel B Ω code count raw n cap :=
    ⟨weakenInto carry news.leavesPackingSteps,weakenInto carry news.entries,weakenInto carry news.repack⟩
  exact atMaximum ks rs ads nk nr na kept removed added latest n cap bound
    (movePart ks nk kept k) (movePart rs nr removed r) (movePart ads na added a)
    (weakenInto carry kc) (weakenInto carry rc) (weakenInto carry ac)
    (weakTrans nk first latest (weakenInto stay lo) belowLeft)
    (weakTrans nr first latest (weakenInto stay hi) belowLeft) belowRight limit
    (weakenInto carry tag) (weakenInto carry report)

#print axioms exact_OpenContextStatWitnessFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelProofV1
