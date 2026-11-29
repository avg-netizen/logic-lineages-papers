module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorHeadProfileChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationPrimaryProof

/-! The two arguments bags retain their exact sorted value under the
original relation between an admitted seed and its representative. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (Slots slot)
open NumberedWindowConstructorHeadProfileChecks (exact_PrimaryHeadProfile exact_AddressBagExact)
open NumberedWindowConstructorHeadProfileTargets (HeadProfile headProfile)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowPreservationPrimaryProof (primary)
open NumberedWindowSyntax (NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
  (exact_OrdinarySourceProfile exact_NumberedSourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

private theorem sameBags (S : Spine.Signature) (K Γ : List Ty) (i : Program 1)
    (slotLeast : Program 3) (x y : Nat) (extras : Bool) (as bs : NArgs)
    (permuted : (as.toList.map (slot S K Γ)).Perm (bs.toList.map (slot S K Γ)))
    (a : ∃ codes, Slots S K Γ as codes ∧
      let sorted := codes.insertionSort (· ≤ ·)
      run (scratchBag i slotLeast (K.map encodeTy) extras) x = numbersNumber sorted ∧
      run (coordinateBag i slotLeast (K.map encodeTy) extras) x = pack sorted)
    (b : ∃ codes, Slots S K Γ bs codes ∧
      let sorted := codes.insertionSort (· ≤ ·)
      run (scratchBag i slotLeast (K.map encodeTy) extras) y = numbersNumber sorted ∧
      run (coordinateBag i slotLeast (K.map encodeTy) extras) y = pack sorted) :
    run (scratchBag i slotLeast (K.map encodeTy) extras) x =
      run (scratchBag i slotLeast (K.map encodeTy) extras) y ∧
    run (coordinateBag i slotLeast (K.map encodeTy) extras) x =
      run (coordinateBag i slotLeast (K.map encodeTy) extras) y := by
  obtain ⟨left,sl,slScratch,slCoord⟩ := a
  obtain ⟨right,sr,srScratch,srCoord⟩ := b
  change as.toList.map (slot S K Γ) = left.map some at sl
  change bs.toList.map (slot S K Γ) = right.map some at sr
  rw [sl,sr] at permuted
  have unwrapped : left.Perm right := by
    simpa [List.map_map,Function.comp_def] using permuted.map (fun a : Option Nat => a.getD 0)
  have sorted := ((List.perm_insertionSort (· ≤ ·) left).trans
    (unwrapped.trans (List.perm_insertionSort (· ≤ ·) right).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort (· ≤ ·) left) (List.pairwise_insertionSort (· ≤ ·) right)
  exact ⟨slScratch.trans ((congrArg numbersNumber sorted).trans srScratch.symm),
    slCoord.trans ((congrArg pack sorted).trans srCoord.symm)⟩

theorem exact_OrdinaryPrimaryCoordinates : OrdinaryPrimaryCoordinates := by
  intro S K Γ i W L f bs r closed scalarFit windowFit leastFit admitted equivalent
  have source := exact_OrdinarySourceProfile S K Γ i W L f bs closed scalarFit windowFit leastFit admitted
  have target := (primary closed equivalent).mp admitted
  have profile := exact_PrimaryHeadProfile S K Γ f.result (.ordinary f bs) r closed admitted equivalent
  cases r with
  | ordinary g cs =>
    have rEq : g.result = f.result := annotation target.1
    have actual : NumericSourceProfile S K Γ i (guardedChildLeast W L)
        (sourceAddress Γ f.result (.ordinary g cs)) g none cs .nil := by
      rw [← rEq]
      exact exact_OrdinarySourceProfile S K Γ i W L g cs closed scalarFit windowFit leastFit (rEq.symm ▸ target)
    have fields := Option.some.inj profile
    have ranks := congrArg (fun a : HeadProfile => a.rank.getD 0) fields
    have bases := (exact_AddressBagExact _ _).mp (congrArg HeadProfile.base fields)
    have baseBags := sameBags S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ f.result (.ordinary f bs)) (sourceAddress Γ f.result (.ordinary g cs))
      false bs cs bases source.base actual.base
    have extrasBags := sameBags S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ f.result (.ordinary f bs)) (sourceAddress Γ f.result (.ordinary g cs))
      true .nil .nil (List.Perm.refl _) source.extras actual.extras
    refine ⟨source.rank.trans (ranks.trans actual.rank.symm),
      source.header.1.trans actual.header.1.symm,source.header.2.trans actual.header.2.symm,?_,?_,?_⟩
    · intro numbered
      exact False.elim (Nat.zero_ne_one (source.header.2.symm.trans numbered))
    · intro extras
      cases extras
      · exact baseBags.1
      · exact extrasBags.1
    · intro extras
      cases extras
      · exact baseBags.2
      · exact extrasBags.2
  | numbered g τ k cs es =>
    have label : (none : Option Nat) = some k := congrArg HeadProfile.label (Option.some.inj profile)
    cases label
  | free | bound | lam | bottom | auxApp => cases profile

theorem exact_NumberedPrimaryCoordinates : NumberedPrimaryCoordinates := by
  intro S K Γ i W L f τ k bs es r closed scalarFit windowFit leastFit admitted equivalent
  have source := exact_NumberedSourceProfile S K Γ i W L f τ k bs es closed scalarFit windowFit leastFit admitted
  have target := (primary closed equivalent).mp admitted
  have profile := exact_PrimaryHeadProfile S K Γ τ (.numbered f τ k bs es) r closed admitted equivalent
  cases r with
  | numbered g τ' j cs ds =>
    have sameType : τ' = τ := annotation target.1
    subst τ'
    have actual := exact_NumberedSourceProfile S K Γ i W L g τ j cs ds closed scalarFit windowFit leastFit target
    have fields := Option.some.inj profile
    have ranks := congrArg (fun a : HeadProfile => a.rank.getD 0) fields
    have labels : k = j := Option.some.inj (congrArg HeadProfile.label fields)
    have bases := (exact_AddressBagExact _ _).mp (congrArg HeadProfile.base fields)
    have extras := List.Perm.of_eq (congrArg HeadProfile.extras fields)
    have baseBags := sameBags S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ τ (.numbered f τ k bs es)) (sourceAddress Γ τ (.numbered g τ j cs ds))
      false bs cs bases source.base actual.base
    have extrasBags := sameBags S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ τ (.numbered f τ k bs es)) (sourceAddress Γ τ (.numbered g τ j cs ds))
      true es ds extras source.extras actual.extras
    refine ⟨source.rank.trans (ranks.trans actual.rank.symm),
      source.header.1.trans actual.header.1.symm,source.header.2.1.trans actual.header.2.1.symm,
      fun _ => source.header.2.2.trans (labels.trans actual.header.2.2.symm),?_,?_⟩
    · intro extra
      cases extra
      · exact baseBags.1
      · exact extrasBags.1
    · intro extra
      cases extra
      · exact baseBags.2
      · exact extrasBags.2
  | ordinary g cs =>
    have label : some k = (none : Option Nat) := congrArg HeadProfile.label (Option.some.inj profile)
    cases label
  | free | bound | lam | bottom | auxApp => cases profile

#print axioms exact_OrdinaryPrimaryCoordinates
#print axioms exact_NumberedPrimaryCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
