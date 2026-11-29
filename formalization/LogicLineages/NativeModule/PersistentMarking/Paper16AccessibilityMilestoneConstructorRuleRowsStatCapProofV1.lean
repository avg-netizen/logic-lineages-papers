module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCoverBoundsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimaryCoverChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementNumericFieldsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsEvaluationProof (exactAdditionEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticCoverBoundsChecks (exact_SourceSelectedCover)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec exact_LiteralFieldBounds)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAtomicRefinementNumericFieldsProof (literalFields)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowPrimary (Primary)
open NumberedWindowPrimaryCoverChecks (exact_FinitePrimaryClassCover)
open NumberedWindowPrimaryCoverSyntax (cover)
open NumberedWindowScalarAlgorithm (vertices)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1

private theorem memberLt {xs : List Nat} {a : Nat} (p : a ∈ xs) :
    a < numbersNumber xs := by
  induction xs with
  | nil => cases p
  | cons x rest ih =>
    rcases List.mem_cons.mp p with rfl | tail
    · change a < 1 + Nat.pair a (numbersNumber rest)
      have h := Nat.left_le_pair a (numbersNumber rest)
      omega
    · change a < 1 + Nat.pair x (numbersNumber rest)
      have h := Nat.right_le_pair x (numbersNumber rest)
      have prev := ih tail
      omega

private theorem literalCover (S : Spine.Signature) (K : List Ty) (q : NTerm) :
    vertices (fixed S K) (encodeTerm q) = (cover S K q).map encodeTerm := by
  have same := congrArg (fun o : Option (List Nat) => o.getD [])
    (exact_SourceSelectedCover S K (encodeTerm q))
  simpa only [vertices,fixed,NumberedWindowAdmissionTargets.window,exact_TermCodec.2.1,
    Option.map_some,Option.getD_some] using same

private theorem coveredRaw {S K Γ τ q x}
    (closed : DecisionSourceUniverse.Closed K) (xWindow : InWindow S K (finiteC Γ) τ x)
    (sameClass : Primary S K (finiteC Γ) τ q x) :
    encodeTerm q ≤ numbersNumber (vertices (fixed S K) (encodeTerm x)) := by
  rw [literalCover]
  have h := exact_FinitePrimaryClassCover S K (finiteC Γ) τ x q closed xWindow (.symm sameClass)
  exact (memberLt (List.mem_map.mpr ⟨q,h,rfl⟩)).le

private theorem codeComponents (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b := by
  let m := a+b
  have sq : m ≤ m*m := Nat.le_mul_self m
  have square : m ≤ pair a b := sq.trans (Nat.le_add_right _ _)
  exact ⟨(Nat.le_add_right _ _).trans square,(Nat.le_add_left _ _).trans square⟩

private theorem argBounds (as : NArgs) :
    as.toList.length ≤ encodeArgs as ∧ ∀ a ∈ as.toList, encodeTerm a ≤ encodeArgs as := by
  cases as with
  | nil => simp [NArgs.toList,encodeArgs]
  | cons a as =>
    obtain ⟨len,member⟩ := argBounds as
    obtain ⟨head,tail⟩ := codeComponents (encodeTerm a) (encodeArgs as)
    refine ⟨Nat.succ_le_succ (len.trans tail),?_⟩
    intro b found
    rcases List.mem_cons.mp (show b ∈ a :: as.toList from found) with rfl | prior
    · exact head.trans (Nat.le_succ _)
    · exact (member b prior).trans (tail.trans (Nat.le_succ _))
termination_by sizeOf as

private theorem boundValue (S : Spine.Signature) (K Γ : List Ty) (τ : Ty)
    (C : Program 3) (x y : NTerm)
    (fit : ∀ n, evaluate (scratchVertices C (fixed S K)) (n ::ᵥ nil) =
      numbersNumber (vertices (fixed S K) n)) :
    evaluate (statOwnerCap C (fixed S K))
      (sourceAddress Γ τ y ::ᵥ sourceAddress Γ τ x ::ᵥ nil) =
    numbersNumber (vertices (fixed S K) (encodeTerm y)) +
      numbersNumber (vertices (fixed S K) (encodeTerm x)) := by
  let xs := sourceAddress Γ τ y ::ᵥ sourceAddress Γ τ x ::ᵥ nil
  let p : Program 1 := .composition (scratchVertices C (fixed S K)) (fun _ => rawLeast)
  have atAddress (q : NTerm) : run p (sourceAddress Γ τ q) =
      numbersNumber (vertices (fixed S K) (encodeTerm q)) := by
    change evaluate (.composition (scratchVertices C (fixed S K)) (fun _ => rawLeast))
      (sourceAddress Γ τ q ::ᵥ nil) = _
    rw [evaluate,vectorOne]
    change evaluate (scratchVertices C (fixed S K)) (run rawLeast (sourceAddress Γ τ q) ::ᵥ nil) = _
    rw [sourceAddress,(literalFields (pack (Γ.map encodeTy)) (encodeTy τ) (encodeTerm q)).2.2,fit]
  have projection (j : Fin 2) :
      evaluate (.composition p (fun _ => .projection j)) xs = run p (xs.get j) := by
    rw [evaluate,vectorOne] <;> rfl
  change evaluate (.composition addition ![
    .composition p (fun _ => .projection 0),.composition p (fun _ => .projection 1)]) xs = _
  rw [evaluate,vectorTwo]
  change evaluate addition
    (evaluate (.composition p (fun _ => .projection 0)) xs ::ᵥ
      evaluate (.composition p (fun _ => .projection 1)) xs ::ᵥ nil) = _
  rw [projection 0,projection 1]
  change evaluate addition (run p (sourceAddress Γ τ y) ::ᵥ run p (sourceAddress Γ τ x) ::ᵥ nil) = _
  rw [atAddress,atAddress,exactAdditionEvaluation]

theorem exact_StatOwnerCapCorrect : StatOwnerCapCorrect := by
  intro S K Γ C f g k bs es out x y part s q r currentCap closed fit xWindow yWindow primaryX primaryY partition
  have qsmall := coveredRaw closed xWindow primaryX
  have rsmall := coveredRaw closed yWindow primaryY
  have computed : currentCap =
      numbersNumber (vertices (fixed S K) (encodeTerm y)) +
        numbersNumber (vertices (fixed S K) (encodeTerm x)) :=
    boundValue S K Γ g.result C x y fit
  rw [computed]
  let cap := numbersNumber (vertices (fixed S K) (encodeTerm y)) +
    numbersNumber (vertices (fixed S K) (encodeTerm x))
  have sourceBound : encodeArgs bs ≤ cap := by
    have h : encodeArgs bs < encodeTerm (.numbered f g.result (k+1) bs es) :=
      exact_LiteralFieldBounds.2.1 5
        [encodeHead f,encodeTy g.result,k+1,encodeArgs bs,encodeArgs es] _ (by simp)
    exact h.le.trans (qsmall.trans (Nat.le_add_left _ _))
  have targetBound : encodeArgs out ≤ cap := by
    have h : encodeArgs out < encodeTerm (.ordinary g out) :=
      exact_LiteralFieldBounds.2.1 4 [encodeHead g,encodeArgs out] _ (by simp)
    exact h.le.trans (rsmall.trans (Nat.le_add_right _ _))
  obtain ⟨lenBase,rawBase⟩ := argBounds bs
  obtain ⟨lenOut,rawOut⟩ := argBounds out
  have sourceLen := partition.1.length_eq
  have targetLen := partition.2.1.length_eq
  simp only [List.length_append] at sourceLen targetLen
  have nBase := lenBase.trans sourceBound
  have nOut := lenOut.trans targetBound
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · intro b seen
    exact (rawBase b (partition.1.mem_iff.mpr (List.mem_append_right _ seen))).trans sourceBound
  · intro a seen
    exact (rawOut a (partition.2.1.mem_iff.mpr (List.mem_append_right _ seen))).trans targetBound
  · intro a seen
    exact (rawBase a (partition.1.mem_iff.mpr (List.mem_append_left _ seen))).trans sourceBound

#print axioms exact_StatOwnerCapCorrect

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapProofV1
