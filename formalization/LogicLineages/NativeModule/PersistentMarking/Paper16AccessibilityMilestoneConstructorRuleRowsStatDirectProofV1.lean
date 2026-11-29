module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAllContextChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldsProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorRepresentationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (evaluate)
open List.Vector
open NumberedWindowArithmeticAllContextBits (addressBit addressRSBit)
open NumberedWindowArithmeticAllContextChecks (exact_AdmittedAddressBit)
open NumberedWindowArithmeticDirectAlgorithmChecks (exact_OriginalMultisetCheckerValues)
open NumberedWindowArithmeticDirectCode (directMultisetCodeBit encodeDirectWitness)
open NumberedWindowArithmeticDirectCodeChecks (exact_DirectMultisetWitnessCodec)
open NumberedWindowArithmeticDirectMultisetBits
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactOrderedFieldCodec)
open NumberedWindowArithmeticFieldsProof (fieldsRound)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarChecks (exact_ScalarAddress)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowConstructorRepresentationProof (ownerParts)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectCoreCalibrationProof (exact_OriginalDirectCoreNumeric)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowSimulationData (classOf)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
  (exact_NumberedPrimaryCoordinates exact_OrdinaryPrimaryCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
  (exact_NumberedSourceProfile exact_OrdinarySourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1 (exact_StatOwnerCapCorrect)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1 (exact_StatInsertionChoice)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1 (statInsertion)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionProofV1 (exact_StatPartitionEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1 (statPart)

private theorem executeSlots {S K Γ} (xs : List NTerm) (codes : List Nat)
    (exactSlots : xs.map (slot S K Γ) = codes.map some) :
    xs.mapM (slot S K Γ) = some codes := by
  induction xs generalizing codes with
  | nil =>
    cases codes with
    | nil => rfl
    | cons a tail => simp at exactSlots
  | cons q rest ih =>
    cases codes with
    | nil => simp at exactSlots
    | cons a tail =>
      simp only [List.map_cons,List.cons.injEq] at exactSlots
      simp only [List.mapM_cons,exactSlots.1,ih tail exactSlots.2] <;> rfl

private theorem mappedPartition {S K Γ} {xs keep rest : List NTerm} {source k r : List Nat}
    (h : xs.Perm (keep ++ rest))
    (xsRead : xs.map (slot S K Γ) = source.map some)
    (keepRead : keep.map (slot S K Γ) = k.map some)
    (restRead : rest.map (slot S K Γ) = r.map some) :
    source.Perm (k ++ r) := by
  have observed := h.map (slot S K Γ)
  rw [xsRead,List.map_append,keepRead,restRead,← List.map_append] at observed
  simpa [List.map_map,Function.comp_def] using observed.map (fun a => a.getD 0)

private theorem typedCodes {S K Γ} (closed : DecisionSourceUniverse.Closed K)
    (xs : List NTerm) (codes : List Nat)
    (typed : ∀ x ∈ xs, InWindow S K (finiteC Γ) x.type x)
    (slots : xs.map (slot S K Γ) = codes.map some) :
    typedAddressListBit S K codes = true := by
  apply List.all_eq_true.mpr
  intro n found
  have fromTerm : some n ∈ xs.map (slot S K Γ) := by
    rw [slots]
    exact List.mem_map.mpr ⟨n,found,rfl⟩
  obtain ⟨q,present,actual⟩ := List.mem_map.mp fromTerm
  obtain ⟨least,hLeast,code⟩ := Option.map_eq_some_iff.mp actual
  let seed := (⟨q,typed q present⟩ : NumberedWindowSimulationData.WindowCarrier S K (finiteC Γ) q.type)
  exact (exact_AdmittedAddressBit S K n closed).mpr
    ⟨Γ,q.type,least,classOf seed,code,seed,rfl,hLeast⟩

private theorem insertions {S K Γ} (closed : DecisionSourceUniverse.Closed K)
    (removed added : List NTerm) (old : List Nat) (cap : Nat)
    (oldRead : removed.map (slot S K Γ) = old.map some)
    (typed : ∀ b ∈ removed, InWindow S K (finiteC Γ) b.type b)
    (oldRaw : ∀ b ∈ removed, encodeTerm b ≤ cap)
    (addRaw : ∀ a ∈ added, encodeTerm a ≤ cap)
    (dominators : ∀ a ∈ added, ∃ b ∈ removed, NumberedWindowRules.MarkDecrease b a) :
    ∃ ins, added.mapM (statInsertion S K Γ removed) = some ins ∧
      added.map (slot S K Γ) = (ins.map InsertedOccurrence.target).map some ∧
      ins.all (insertionBit S K old) = true := by
  induction added with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons a tail ih =>
    obtain ⟨e,b,compiled,present,oldCode,newCode,related,_⟩ :=
      exact_StatInsertionChoice S K Γ removed a cap closed typed oldRaw (addRaw a List.mem_cons_self)
        (dominators a List.mem_cons_self)
    obtain ⟨rest,read,addSlots,checked⟩ :=
      ih (fun x m => addRaw x (List.mem_cons_of_mem _ m))
        (fun x m => dominators x (List.mem_cons_of_mem _ m))
    have found : some e.dominator ∈ old.map some := by
      rw [← oldRead]
      exact List.mem_map.mpr ⟨b,present,oldCode⟩
    have belongs := List.mem_map.mp found
    obtain ⟨n,seen,code⟩ := belongs
    have m : e.dominator ∈ old := (Option.some.inj code) ▸ seen
    have bit : insertionBit S K old e = true := by simp [insertionBit,m,related]
    refine ⟨e::rest,?_,?_,?_⟩
    · simp only [List.mapM_cons,compiled,read] <;> rfl
    · simp only [List.map_cons,newCode,addSlots]
    · simp [List.all_cons,bit,checked]

theorem exact_StatDirectAcceptance : StatDirectAcceptance := by
  intro S K Γ C i W L path count f g k bs es out x y part s source target bag
    closed iFit pathFit countFit window least coverFit before after xFit yFit primaryX primaryY partition
  let q := NTerm.numbered f g.result (k+1) bs es
  let r := NTerm.ordinary g out
  let G := guardedChildLeast W L
  let types := K.map encodeTy
  let cap := evaluate (statOwnerCap C (fixed S K))
    (sourceAddress Γ g.result y ::ᵥ sourceAddress Γ g.result x ::ᵥ nil)
  obtain ⟨_,_,_,remRaw,addRaw,_⟩ :=
    exact_StatOwnerCapCorrect S K Γ C f g k bs es out x y part closed coverFit xFit yFit primaryX primaryY partition
  have sourceTyped := (ownerParts (.numbered f g.result (k+1) bs es) before).2.1
  have targetTyped := (ownerParts (.ordinary g out) after).2.1
  have keptFit : ∀ a ∈ part.kept, InWindow S K (finiteC Γ) a.type a :=
    fun a seen => sourceTyped a (partition.1.mem_iff.mpr (List.mem_append_left _ seen))
  have removedFit : ∀ a ∈ part.removed, InWindow S K (finiteC Γ) a.type a :=
    fun a seen => sourceTyped a (partition.1.mem_iff.mpr (List.mem_append_right _ seen))
  obtain ⟨keep,keepRead,_⟩ :=
    exact_StatPartitionEvaluation S K Γ W L g.result q r part 0 closed window least keptFit
  obtain ⟨removed,remRead,_⟩ :=
    exact_StatPartitionEvaluation S K Γ W L g.result q r part 1 closed window least removedFit
  obtain ⟨ins,readIns,addRead,accepted⟩ :=
    insertions closed part.removed part.added removed cap remRead removedFit remRaw addRaw partition.2.2.2
  let w : DirectMultisetWitness := ⟨keep,removed,ins⟩
  have code : statDirectWitness S K Γ part = some w := by
    have first : statPart part 0 = part.kept := rfl
    have second : statPart part 1 = part.removed := rfl
    rw [first] at keepRead
    rw [second] at remRead
    have keptRun : part.kept.mapM (slot S K Γ) = some keep :=
      executeSlots part.kept keep keepRead
    have removedRun : part.removed.mapM (slot S K Γ) = some removed :=
      executeSlots part.removed removed remRead
    rw [statDirectWitness,keptRun,removedRun,readIns] <;> rfl
  have beforeProfile := exact_NumberedSourceProfile S K Γ i W L f g.result (k+1) bs es
    closed iFit window least before
  have targetProfile := exact_OrdinarySourceProfile S K Γ i W L g out closed iFit window least after
  have sameSrc := exact_NumberedPrimaryCoordinates S K Γ i W L f g.result (k+1) bs es x
    closed iFit window least before primaryX
  have sameDst := exact_OrdinaryPrimaryCoordinates S K Γ i W L g out y closed iFit window least after primaryY
  obtain ⟨src,srcSlots,_,srcBag⟩ := beforeProfile.base
  obtain ⟨dst,dstSlots,_,dstBag⟩ := targetProfile.base
  let srcSorted := src.insertionSort (· ≤ ·)
  let dstSorted := dst.insertionSort (· ≤ ·)
  have a : run (coordinateBag i G types false) (sourceAddress Γ g.result x) = pack srcSorted :=
    (sameSrc.coordinate false).symm.trans srcBag
  have b : run (coordinateBag i G types false) (sourceAddress Γ g.result y) = pack dstSorted :=
    (sameDst.coordinate false).symm.trans dstBag
  have sourcePerm := (List.perm_insertionSort (· ≤ ·) src).trans
    (mappedPartition partition.1 srcSlots keepRead remRead)
  have targetPerm := (List.perm_insertionSort (· ≤ ·) dst).trans
    (mappedPartition partition.2.1 dstSlots keepRead addRead)
  have sourceGood : typedAddressListBit S K srcSorted = true := by
    apply List.all_eq_true.mpr
    intro n found
    exact (List.all_eq_true.mp (typedCodes closed bs.toList src sourceTyped srcSlots)) n
      ((List.perm_insertionSort (· ≤ ·) src).mem_iff.mp found)
  have targetGood : typedAddressListBit S K dstSorted = true := by
    apply List.all_eq_true.mpr
    intro n found
    exact (List.all_eq_true.mp (typedCodes closed out.toList dst targetTyped dstSlots)) n
      ((List.perm_insertionSort (· ≤ ·) dst).mem_iff.mp found)
  have nonempty : removed.isEmpty = false := by
    cases removed with
    | nil =>
      have h : part.removed.map (slot S K Γ) = [] := remRead
      exact False.elim (partition.2.2.1 (List.map_eq_nil_iff.mp h))
    | cons first rest => rfl
  have sourceDecision : decide (srcSorted.Perm (w.kept ++ w.removed)) = true :=
    decide_eq_true (show srcSorted.Perm (w.kept ++ w.removed) from sourcePerm)
  have targetDecision : decide (dstSorted.Perm (w.kept ++ w.inserted.map InsertedOccurrence.target)) = true :=
    decide_eq_true (show dstSorted.Perm (w.kept ++ w.inserted.map InsertedOccurrence.target) from targetPerm)
  have removal : w.removed.isEmpty = false := nonempty
  have entries : w.inserted.all (insertionBit S K w.removed) = true := accepted
  have acceptedWitness : directMultisetBit S K srcSorted dstSorted w = true := by
    simp only [directMultisetBit,sourceGood,targetGood,sourceDecision,targetDecision,
      removal,entries,Bool.not_false,Bool.true_and] <;> rfl
  refine ⟨w,code,?_⟩
  change evaluate _ (run (coordinateBag i G types false) (sourceAddress Γ g.result x) ::ᵥ
    encodeDirectWitness w ::ᵥ run (coordinateBag i G types false) (sourceAddress Γ g.result y) ::ᵥ nil) = 1
  rw [a,b,exact_OriginalDirectCoreNumeric i path count _ _ iFit pathFit countFit,
    exact_ScalarAddress S K,exact_OriginalMultisetCheckerValues.2 S K]
  rw [directMultisetCodeBit,← exact_ExactOrderedFieldCodec.1,fieldsRound,fieldsRound,
    exact_DirectMultisetWitnessCodec.2.1]
  change (directMultisetBit S K srcSorted dstSorted w).toNat = 1
  rw [acceptedWitness] <;> rfl

#print axioms exact_StatDirectAcceptance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectProofV1
