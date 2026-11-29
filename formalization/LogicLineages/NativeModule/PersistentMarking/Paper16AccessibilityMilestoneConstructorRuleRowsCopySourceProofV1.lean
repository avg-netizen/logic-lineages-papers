module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowActualPairAlgorithmChecks (currentPair)
open NumberedWindowArithmeticBinderCode (encodeBinders)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (Slots slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NArgs NTerm ownerCopies)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1 (exact_NumberedPrimaryCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1 (exact_NumberedSourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1 (exact_NumericCopyGuard)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1 (SharedLabelFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1 (exact_LabelGateEvaluation)

private theorem sameBag (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (G : Program 3)
    (fields : NArgs) (extra : Bool) (x y : Nat)
    (old : ∃ codes, Slots S K Γ fields codes ∧
      run (scratchBag i G (K.map encodeTy) extra) x = numbersNumber (codes.insertionSort (· ≤ ·)) ∧
      run (coordinateBag i G (K.map encodeTy) extra) x = pack (codes.insertionSort (· ≤ ·)))
    (fresh : ∃ codes, Slots S K Γ fields codes ∧
      run (scratchBag i G (K.map encodeTy) extra) y = numbersNumber (codes.insertionSort (· ≤ ·)) ∧
      run (coordinateBag i G (K.map encodeTy) extra) y = pack (codes.insertionSort (· ≤ ·))) :
    run (scratchBag i G (K.map encodeTy) extra) y = run (scratchBag i G (K.map encodeTy) extra) x ∧
    run (coordinateBag i G (K.map encodeTy) extra) y = run (coordinateBag i G (K.map encodeTy) extra) x := by
  obtain ⟨a,ha,sa,ca⟩ := old
  obtain ⟨b,hb,sb,cb⟩ := fresh
  have same : a.map some = b.map some := ha.symm.trans hb
  have codes : a = b := by
    have unmapped := congrArg (List.map (fun code : Option Nat => code.getD 0)) same
    simpa [List.map_map,Function.comp_def] using unmapped
  subst b
  exact ⟨sb.trans sa.symm,cb.trans ca.symm⟩

private theorem lowerCopy (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (f : Head) (τ σ : Ty) (k : Nat) (bs es : NArgs) (src dst : NTerm)
    (closed : DecisionSourceUniverse.Closed K) (iFit : ScalarFit i (scalar (fixed S K)))
    (wFit : ActualPackedWindow (fixed S K) W) (lFit : ActualLeastCalibration (fixed S K) L)
    (rank : Q.rank = headRank S K)
    (base : Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false)
    (before : InWindow S K (finiteC Γ) τ (.numbered f τ (k+1) bs es))
    (after : InWindow S K (finiteC Γ) σ (.numbered f σ k bs es))
    (sourceClass : Primary S K (finiteC Γ) τ (.numbered f τ (k+1) bs es) src)
    (copyClass : Primary S K (finiteC Γ) σ (.numbered f σ k bs es) dst) :
    evaluate (canonicalLower i (guardedChildLeast W L) (K.map encodeTy) Q)
      (sourceAddress Γ σ dst ::ᵥ sourceAddress Γ τ src ::ᵥ nil) = 1 := by
  let G := guardedChildLeast W L
  let x := sourceAddress Γ τ src
  let y := sourceAddress Γ σ dst
  have leftSource := exact_NumberedSourceProfile S K Γ i W L f τ (k+1) bs es closed iFit wFit lFit before
  have rightSource := exact_NumberedSourceProfile S K Γ i W L f σ k bs es closed iFit wFit lFit after
  have leftCanonical := exact_NumberedPrimaryCoordinates S K Γ i W L f τ (k+1) bs es src
    closed iFit wFit lFit before sourceClass
  have rightCanonical := exact_NumberedPrimaryCoordinates S K Γ i W L f σ k bs es dst
    closed iFit wFit lFit after copyClass
  have same := sameBag S K Γ i G bs false _ _ leftSource.base rightSource.base
  have fields : SharedLabelFields i G (K.map encodeTy) Q y x := by
    constructor
    · rw [rank,← rightCanonical.rank,← leftCanonical.rank,rightSource.rank,leftSource.rank]
    · rw [base,← rightCanonical.coordinate false,← leftCanonical.coordinate false]
      exact same.2
    · rw [← rightCanonical.scratch false,← leftCanonical.scratch false]
      exact same.1
    · exact rightCanonical.numbered.symm.trans rightSource.header.2.1
  have numbered := leftCanonical.numbered.symm.trans leftSource.header.2.1
  have smaller : run finiteLabelValue y < run finiteLabelValue x := by
    rw [← rightCanonical.label rightSource.header.2.1,← leftCanonical.label leftSource.header.2.1,
      rightSource.header.2.2,leftSource.header.2.2]
    exact Nat.lt_succ_self k
  have extra : run (scratchBag i G (K.map encodeTy) true) y =
      run (scratchBag i G (K.map encodeTy) true) x := by
    rw [← rightCanonical.scratch true,← leftCanonical.scratch true]
    exact (sameBag S K Γ i G es true _ _ leftSource.extras rightSource.extras).1
  exact (exact_LabelGateEvaluation i G (K.map encodeTy) Q y x fields).2 numbered smaller extra

private theorem copyShape (f : Head) (k : Nat) (bs es : NArgs) (ds : List Ty) (q : NTerm)
    (found : q ∈ (ownerCopies f k bs es ds).toList) :
    ∃ σ, q = .numbered f σ k bs es := by
  induction ds with
  | nil => simp [ownerCopies,NArgs.toList] at found
  | cons σ ds ih =>
    change q ∈ .numbered f σ k bs es :: (ownerCopies f k bs es ds).toList at found
    rcases List.mem_cons.mp found with same | tail
    · exact ⟨σ,same⟩
    · exact ih tail

private theorem binders (Γ : List Ty) : pack (Γ.map encodeTy) = encodeBinders Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp [pack,encodeBinders,ih,currentPair]

theorem exact_CanonicalSelfCopiesLower : CanonicalSelfCopiesLower := by
  intro S K Γ i W L Q f τ k bs es domains src codes closed iFit wFit lFit rank base before
    sourceClass typed slots
  let G := guardedChildLeast W L
  let p := canonicalLower i G (K.map encodeTy) Q
  let x := sourceAddress Γ τ src
  rw [exact_NumericCopyGuard p _ x]
  suffices all : (codes.insertionSort (· ≤ ·)).all
      (fun child => evaluate p (child ::ᵥ x ::ᵥ nil) == 1) = true by rw [all]; rfl
  apply List.all_eq_true.mpr
  intro child found
  apply beq_iff_eq.mpr
  have seen : child ∈ codes := (List.perm_insertionSort (· ≤ ·) codes).mem_iff.mp found
  have listed : some child ∈ (ownerCopies f k bs es domains).toList.map (slot S K Γ) := by
    rw [show (ownerCopies f k bs es domains).toList.map (slot S K Γ) = codes.map some from slots]
    exact List.mem_map.mpr ⟨child,seen,rfl⟩
  obtain ⟨q,qIn,qSlot⟩ := List.mem_map.mp listed
  have after := typed q qIn
  obtain ⟨σ,rfl⟩ := copyShape f k bs es domains q qIn
  obtain ⟨code,dst,least,_,encoded,_,related,_,_⟩ :=
    exact_LeastCodeSpecification S K Γ σ (.numbered f σ k bs es) closed after
  have e : sourceAddress Γ σ dst = child := by
    have address : encodeAddress ⟨Γ,σ,code⟩ = sourceAddress Γ σ dst := by
      rw [encodeAddress,exact_ExactTaggedNodeCodec.1,← binders Γ]
      simp only [sourceAddress,encoded] <;> rfl
    have actual : slot S K Γ (.numbered f σ k bs es) = some (sourceAddress Γ σ dst) := by
      simpa only [slot,NTerm.type,least,Option.map_some,address]
    exact Option.some.inj (actual.symm.trans qSlot)
  rw [← e]
  exact lowerCopy S K Γ i W L Q f τ σ k bs es src dst closed iFit wFit lFit rank base
    before after sourceClass related

#print axioms exact_CanonicalSelfCopiesLower

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceProofV1
