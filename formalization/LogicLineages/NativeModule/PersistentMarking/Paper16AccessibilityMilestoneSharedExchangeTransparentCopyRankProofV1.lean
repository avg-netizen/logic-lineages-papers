module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 `9aec70d4dca486f03a73070c0de35fce72ce376c245f0ad8f9a02e4e77f1f600`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (rank compareRanks)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode headRank rankTable rankDispatch rankQuery)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
  (copyReplayPairs copyOwnerListTerm copyPayload)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem numeralLess (x y : Nat) (smaller : x < y) :
    D B Γ (ltF (numeral x : OTerm α) (numeral y)) := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => omega
    | succ y => exact zeroBelowSuccessor (numeral y)
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y =>
      exact successorOrder (numeral x) (numeral y) (ih y (Nat.lt_of_succ_lt_succ smaller))

private theorem query (p : Nat) (x value out : OTerm α)
    (read : D B Γ (unary headCode value x))
    (compare : D B Γ (programGraph equalityTest out ![value,numeral p])) :
    D B Γ (unary (rankQuery p) out x) := by
  apply compositionValue equalityTest ![headCode,literal 1 p] out ![x] ![value,numeral p] compare
  intro i
  exact Fin.cases read (Fin.cases (literalGraph p ![x]) (fun k => Fin.elim0 k)) i

private theorem knownRank (rows : List (Nat × Nat)) (x : OTerm α) (f n : Nat)
    (read : D B Γ (unary headCode (numeral f) x))
    (listed : (f,n) ∈ rows) (unique : ∀ p ∈ rows, p.1 = f → p.2 = n) :
    D B Γ (unary (rankDispatch rows) (numeral n) x) := by
  induction rows with
  | nil => cases listed
  | cons p rest ih =>
    obtain ⟨h,m⟩ := p
    by_cases e : h = f
    · subst h
      have matchesRank : m = n := unique (f,m) List.mem_cons_self rfl
      subst m
      exact successorBranchIntro (rankQuery f) (rankDispatch rest) (literal 1 n)
        (numeral n) z ![x] (query f x (numeral f) (suc z) read (equalitySelf (numeral f)))
        (literalGraph n ![x])
    · have different : D B Γ (eqn (numeral f) (numeral h : OTerm α)).not :=
        ⟨Derivation.implicationIntroduction
          (numeralNeApply f h (fun same => e same.symm) (Derivation.hypothesis List.mem_cons_self))⟩
      have skip := query h x (numeral f) z read (equalityReject _ _ different)
      have present : (f,n) ∈ rest := by
        rcases List.mem_cons.mp listed with same | later
        · exact (e (congrArg Prod.fst same).symm).elim
        · exact later
      exact zeroBranchIntro (rankQuery h) (rankDispatch rest) (literal 1 m) (numeral n) ![x] skip
        (ih present (fun p mem => unique p (List.mem_cons_of_mem _ mem)))

private theorem rankAt (S : Spine.Signature) (K : List Ty) (q : OTerm α) (f n : Nat)
    (known : rank S.entries f = some n) (mem : f ∈ (fixed S K).window.2)
    (read : D B Γ (unary (field 0) (numeral f) q)) :
    D B Γ (unary (headRank S K) (numeral n) (addressTerm z z q)) := by
  have head : D B Γ (unary headCode (numeral f) (addressTerm z z q)) :=
    makeUnary (field 0) rawLeast (numeral f) (addressTerm z z q) q read
      (literalAddress (body := B) (Γ := Γ) z z q).2.2.2
  apply knownRank (rankTable S K) (addressTerm z z q) f n head
  · exact List.mem_filterMap.mpr ⟨f,mem,by simp [known]⟩
  · intro p hp same
    obtain ⟨u,_,found⟩ := List.mem_filterMap.mp hp
    cases e : rank S.entries u with
    | none => simp [e] at found
    | some j =>
      have pair : (u,j) = p := by simpa only [e,Option.map_some,Option.some.injEq] using found
      have eq : u = f := (congrArg Prod.fst pair).trans same
      subst u
      exact (congrArg Prod.snd pair).symm.trans (Option.some.inj (e.symm.trans known))

private theorem atEndpoint (S : Spine.Signature) (K : List Ty) (side : Fin 3)
    (xs : Fin 3 → OTerm α) (out : OTerm α)
    (haveRank : D B Γ (unary (headRank S K) out (addressTerm z z (xs side)))) :
    D B Γ (programGraph (copyEndpointRank S K side) out xs) := by
  have addr : D B Γ (programGraph (copyRankAddress side) (addressTerm z z (xs side)) xs) := by
    apply compositionValue addressEmitter ![constantZero 3,constantZero 3,.projection side]
      (addressTerm z z (xs side)) xs ![z,z,xs side] (addressGraph z z (xs side))
    intro i
    exact Fin.cases (constantZeroValue xs) (Fin.cases (constantZeroValue xs)
      (Fin.cases (projectionValue side xs) (fun k => Fin.elim0 k))) i
  apply compositionValue (headRank S K) ![copyRankAddress side] out xs ![addressTerm z z (xs side)] haveRank
  intro i
  obtain rfl := Fin.eq_zero i
  exact addr

private theorem orderedHeads (S : Spine.Signature) (K : List Ty) (f g : Nat)
    (listed : (f,g) ∈ copyReplayPairs S K) :
    ∃ m n, f ∈ (fixed S K).window.2 ∧ g ∈ (fixed S K).window.2 ∧
      rank S.entries f = some m ∧ rank S.entries g = some n ∧ n < m := by
  obtain ⟨generated,compared⟩ := List.mem_filter.mp listed
  obtain ⟨f',src,inner⟩ := List.mem_flatMap.mp generated
  obtain ⟨g',dst,eq⟩ := List.mem_map.mp inner
  have left : f' = f := congrArg Prod.fst eq
  have right : g' = g := congrArg Prod.snd eq
  change compareRanks true S.entries f g = true at compared
  unfold compareRanks at compared
  cases a : rank S.entries f with
  | none => simp [a] at compared
  | some m =>
    cases b : rank S.entries g with
    | none => simp [a,b] at compared
    | some n =>
      have lt : n < m := by simpa [a,b] using compared
      exact ⟨m,n,left ▸ src,right ▸ dst,by simp [a],by simp [b],lt⟩

theorem exact_OpenCopyEmitterRankMask : OpenCopyEmitterRankMask := by
  intro S K f g B α Γ t k bs es q r listed member
  let h : OTerm α := numeral f
  let l : OTerm α := numeral g
  let args := copyOwnerListTerm h k bs es (declaration g).2
  let xs : Fin 3 → OTerm α := ![q,copyPayload,r]
  obtain ⟨m,n,src,dst,first,second,dec⟩ := orderedHeads S K f g listed
  have srcHead : D B Γ (unary (field 0) h q) :=
    (packedNode (literal 1 5) (numeral 5) [h,t,suc k,bs,es] (literalGraph 5 ![q])).2.1
  have dstHead : D B Γ (unary (field 0) l r) :=
    (packedNode (literal 1 4) (numeral 4) [l,args] (literalGraph 4 ![r])).2.1
  have source := atEndpoint S K 0 xs (numeral m) (rankAt S K q f m first src srcHead)
  have target := atEndpoint S K 2 xs (numeral n) (rankAt S K r g n second dst dstHead)
  have order : D B Γ (bit (copyRankStrict S K) xs) := by
    apply compositionValue ltTest ![copyEndpointRank S K 2,copyEndpointRank S K 0]
      (suc z) xs ![numeral n,numeral m] (acceptOfLess _ _ (numeralLess n m dec))
    intro i
    exact Fin.cases target (Fin.cases source (fun k => Fin.elim0 k)) i
  have memberAt : D B Γ (bit (copyRankSourceMember S K) xs) := by
    apply compositionValue (literalMember (fixed S K).window.2) ![frameSlot 0 0] (suc z) xs ![h] member
    intro i
    obtain rfl := Fin.eq_zero i
    exact onTape (field 0) 0 h xs srcHead
  exact successorBranchIntro (copyRankSourceMember S K) (literal 3 1) (copyRankStrict S K)
    (suc z) z xs memberAt order

#print axioms exact_OpenCopyEmitterRankMask

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyRankProofV1
