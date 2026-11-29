module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowBindingChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (actualConjunctionEvaluation)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree exactEqualityEvaluation)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecEvaluationProof (consEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowBindingChecks (exact_OpenNumberedBeta)
open NumberedWindowConstructorArgumentAddresses (slot Slots)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ScratchAppendOnLists)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1 (exact_NumberedPrimaryCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareValues atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1 (exact_NumberedSourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1 (exact_NumericCopyGuard)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1

private theorem evalTwo {n : Nat} (p : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) xs = evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem evalThree {n : Nat} (p : Program 3) (a b c : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b,c]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ evaluate c xs ::ᵥ nil) := by
  rw [evaluate,vectorThree] <;> rfl

private theorem unaryAt {n : Nat} (p : Program 1) (i : Fin n) (xs : List.Vector Nat n) :
    evaluate (.composition p (fun _ => .projection i)) xs = run p (xs.get i) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem extraCover (target old : List Nat) (arg : Nat)
    (coverage : ∀ a ∈ target, a ∈ old ++ [arg]) :
    evaluate fAbsExtraCover (numbersNumber target ::ᵥ numbersNumber old ::ᵥ arg ::ᵥ nil) = 1 := by
  let xs := numbersNumber target ::ᵥ numbersNumber old ::ᵥ arg ::ᵥ nil
  have single : evaluate (.composition consCode ![.projection 2,constantZero 3]) xs = numbersNumber [arg] := by
    rw [evalTwo]
    exact consEvaluation arg 0
  have joined : evaluate appendFresh xs = numbersNumber (old ++ [arg]) := by
    rw [appendFresh,evalTwo,single]
    exact exact_ScratchAppendOnLists old [arg]
  change evaluate fAbsExtraCover xs = 1
  rw [fAbsExtraCover,evalTwo,joined]
  change evaluate _ (numbersNumber target ::ᵥ numbersNumber (old ++ [arg]) ::ᵥ nil) = 1
  rw [exact_NumericCopyGuard]
  have h : target.all (fun child =>
      evaluate memberOfUnion (child ::ᵥ numbersNumber (old ++ [arg]) ::ᵥ nil) == 1) = true := by
    apply List.all_eq_true.mpr
    intro child found
    apply beq_iff_eq.mpr
    rw [memberOfUnion,evalTwo]
    change evaluate _ (numbersNumber (old ++ [arg]) ::ᵥ child ::ᵥ nil) = 1
    rw [exact_AllInputScratchMembership,numbersRoundTrip,Option.any_some]
    have present : (old ++ [arg]).any (fun head => head == child) = true :=
      List.any_eq_true.mpr ⟨child,coverage child found,by simp⟩
    rw [present] <;> rfl
  rw [h] <;> rfl

private theorem checkOnBags (i : Program 1) (L : Program 3) (types : List Nat)
    (y x arg : Nat) (target old : List Nat)
    (base : run (scratchBag i L types false) y = run (scratchBag i L types false) x)
    (outExtras : run (scratchBag i L types true) y = numbersNumber target)
    (inExtras : run (scratchBag i L types true) x = numbersNumber old)
    (cover : ∀ a ∈ target, a ∈ old ++ [arg]) :
    evaluate (fAbsArgumentsCheck i L types) (y ::ᵥ x ::ᵥ arg ::ᵥ nil) = 1 := by
  let xs := y ::ᵥ x ::ᵥ arg ::ᵥ nil
  have fitsBase : evaluate (fAbsBaseCheck i L types) xs = 1 := by
    rw [fAbsBaseCheck,evalTwo]
    change evaluate (compareValues equalityTest (scratchBag i L types false)) (y ::ᵥ x ::ᵥ nil) = 1
    rw [compareValues,evalTwo]
    simp only [atEndpoint,unaryAt]
    change evaluate equalityTest
      (run (scratchBag i L types false) y ::ᵥ run (scratchBag i L types false) x ::ᵥ nil) = 1
    rw [base,exactEqualityEvaluation,if_pos rfl]
  have fitsExtras : evaluate (fAbsExtrasCheck i L types) xs = 1 := by
    rw [fAbsExtrasCheck,evalThree,unaryAt,unaryAt]
    change evaluate fAbsExtraCover
      (run (scratchBag i L types true) y ::ᵥ run (scratchBag i L types true) x ::ᵥ arg ::ᵥ nil) = 1
    rw [outExtras,inExtras]
    exact extraCover target old arg cover
  change evaluate (fAbsArgumentsCheck i L types) xs = 1
  rw [fAbsArgumentsCheck,actualConjunctionEvaluation,fitsBase,fitsExtras] <;> rfl

private theorem appendList (xs ys : NArgs) : (xs.append ys).toList = xs.toList ++ ys.toList := by
  cases xs with
  | nil => rfl
  | cons a as => simp only [NArgs.append,NArgs.toList,List.cons_append,appendList as ys]
termination_by sizeOf xs

private theorem codesEqual {a b : List Nat} (eq : a.map some = b.map some) : a = b := by
  have decoded := congrArg (List.map (fun x : Option Nat => x.getD 0)) eq
  simpa [List.map_map,Function.comp_def] using decoded

theorem exact_FAbsArgumentCalibration : FAbsArgumentCalibration := by
  intro S K Γ i W L f σ τ k bs es u x y arg ownerTerm instanceTerm closed iFit wFit lFit
    owner instanceFit primaryX primaryY picked
  have inst := exact_OpenNumberedBeta f σ τ k bs es u
  dsimp only [instanceTerm] at instanceFit primaryY
  rw [inst] at instanceFit primaryY
  let G := guardedChildLeast W L
  let types := K.map encodeTy
  let src := sourceAddress Γ (.arrow σ τ) x
  let dst := sourceAddress Γ τ y
  have ownerProfile := exact_NumberedSourceProfile S K Γ i W L f (.arrow σ τ) (k+1) bs es
    closed iFit wFit lFit owner
  have targetProfile := exact_NumberedSourceProfile S K Γ i W L f τ k bs (es.append (.cons u .nil))
    closed iFit wFit lFit instanceFit
  have sameSrc := exact_NumberedPrimaryCoordinates S K Γ i W L f (.arrow σ τ) (k+1) bs es x
    closed iFit wFit lFit owner primaryX
  have sameDst := exact_NumberedPrimaryCoordinates S K Γ i W L f τ k bs (es.append (.cons u .nil)) y
    closed iFit wFit lFit instanceFit primaryY
  obtain ⟨xb,xbSlots,xbValue,_⟩ := ownerProfile.base
  obtain ⟨yb,ybSlots,ybValue,_⟩ := targetProfile.base
  obtain ⟨xe,xeSlots,xeValue,_⟩ := ownerProfile.extras
  obtain ⟨ye,yeSlots,yeValue,_⟩ := targetProfile.extras
  have bases : xb = yb := codesEqual (xbSlots.symm.trans ybSlots)
  have extras : ye = xe ++ [arg] := by
    apply codesEqual
    rw [← yeSlots,appendList,List.map_append,xeSlots,List.map_append]
    change xe.map some ++ [slot S K Γ u] = xe.map some ++ [some arg]
    rw [picked]
  have base : run (scratchBag i G types false) dst = run (scratchBag i G types false) src := by
    rw [← sameSrc.scratch false,← sameDst.scratch false,xbValue,ybValue,bases]
  have out : run (scratchBag i G types true) dst = numbersNumber (ye.insertionSort (· ≤ ·)) :=
    (sameDst.scratch true).symm.trans yeValue
  have old : run (scratchBag i G types true) src = numbersNumber (xe.insertionSort (· ≤ ·)) :=
    (sameSrc.scratch true).symm.trans xeValue
  apply checkOnBags i G types dst src arg _ _ base out old
  intro a found
  have member : a ∈ xe ++ [arg] := by
    rw [← extras]
    exact (List.perm_insertionSort (· ≤ ·) ye).mem_iff.mp found
  rcases List.mem_append.mp member with seen | fresh
  · exact List.mem_append_left _ ((List.perm_insertionSort (· ≤ ·) xe).mem_iff.mpr seen)
  · exact List.mem_append_right _ fresh

#print axioms exact_FAbsArgumentCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationProofV1
