module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAdmissionChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCopyChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowHeadEnumerationChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairOrderProof
import LogicLineages.PersistentMarking.NumberedWindowNumeralGraphChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Frozen targets SHA-256 `8a8b83d21a50f5c3c25e9bc013cf130706359d62ef010e3e362d0d55dc295a13`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue equalEqn outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open NumberedWindowAdmissionChecks (exact_WindowConstants)
open NumberedWindowAdmissionTargets (window)
open NumberedWindowArithmeticCopyChecks (exact_ExactClassRank)
open NumberedWindowArithmeticExchangeAtomsTargets (pairs)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (rank)
open NumberedWindowDomain (HeadInWindow)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowHeadEnumerationChecks (exact_AdmittedHeadEnumeration exact_HeadBit)
open NumberedWindowHeadEnumerationTargets (admittedHeads equivalentHeads)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralTypeMembershipSupportProof (memberToChoices)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalChoices)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairEvaluationProof (pairValue)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparsePairOrderProof (pairInjective)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowNumeralGraphChecks (exact_NumeralGraph)
open NumberedWindowNumeralGraphTargets (inputs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1 (selectedLiteralMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode headRank rankTable rankDispatch rankQuery)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (literalHeadExchange)
open Paper16AccessibilityMilestoneWrappedJoinedRankTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def pairCodes (pairs : HeadPairs) : List Nat :=
  pairs.map (fun p => NumberedWindowPairAlgorithm.pair p.1 p.2)

private theorem pairCodeFields (x y : OTerm α) (a b : Nat)
    (key : D B Γ (eqn (pairTerm x y) (numeral (NumberedWindowPairAlgorithm.pair a b)))) :
    D B Γ (eqn x (numeral a) ⊓ eqn y (numeral b)) := by
  let code : OTerm α := numeral (NumberedWindowPairAlgorithm.pair a b)
  have left := outputTransport pair (pairTerm x y) code ![x,y] key (pairGraph x y)
  have tape : inputs (a ::ᵥ b ::ᵥ nil) = (![numeral a,numeral b] : Fin 2 → OTerm α) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have right : D B Γ (programGraph pair code ![numeral a,numeral b]) := by
    have literalPair := exact_NumeralGraph 2 pair (a ::ᵥ b ::ᵥ nil) B α Γ
    simpa only [pairValue a b,tape,code] using literalPair
  obtain ⟨rule⟩ := pairInjective B α code x y (numeral a) (numeral b)
  obtain ⟨l⟩ := left
  obtain ⟨r⟩ := right
  simpa only [equalEqn] using Nonempty.intro
    (Derivation.implicationElimination (Derivation.weakening (by simp : ∀ p ∈ [], p ∈ Γ) rule)
      (Derivation.conjunctionIntroduction l r))

private theorem splitPairCodes (hp : HeadPairs) (x y : OTerm α) (goal : Formula α)
    (seen : D B Γ (literalChoices (pairCodes hp) (pairTerm x y)))
    (use : ∀ a b, (a,b) ∈ hp → ∀ Δ : List (Formula α),
      (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (eqn x (numeral a)) → D B Δ (eqn y (numeral b)) →
      D B Δ goal) : D B Γ goal := by
  induction hp generalizing Γ with
  | nil => exact seen.map Derivation.explosion
  | cons p tail ih =>
    obtain ⟨a,b⟩ := p
    let first := eqn (pairTerm x y) (numeral (NumberedWindowPairAlgorithm.pair a b))
    let later := literalChoices (pairCodes tail) (pairTerm x y)
    have sum : D B Γ (first ⊔ later) := seen
    apply stationaryCases sum
    · obtain ⟨fields⟩ := pairCodeFields x y a b
        (show D B (first :: Γ) first from ⟨Derivation.hypothesis List.mem_cons_self⟩)
      exact use a b List.mem_cons_self (first :: Γ) (fun p h => List.mem_cons_of_mem _ h)
        ⟨Derivation.conjunctionLeft fields⟩ ⟨Derivation.conjunctionRight fields⟩
    · apply ih (Γ := later :: Γ) ⟨Derivation.hypothesis List.mem_cons_self⟩
      intro a b occurs Δ keep left right
      exact use a b (List.mem_cons_of_mem _ occurs) Δ
        (fun p mem => keep p (List.mem_cons_of_mem _ mem)) left right

theorem exact_OpenLexicalHeadPairCases : OpenLexicalHeadPairCases := by
  intro hp B α Γ x y goal held use
  let codes := pairCodes hp
  have atCode : D B Γ (unary (literalMember codes) (suc z) (pairTerm x y)) := by
    apply compositionRecover (literalMember codes) (fun _ : Fin 1 => pair) (suc z) ![x,y]
      ![pairTerm x y] held
    intro i
    obtain rfl := Fin.eq_zero i
    exact pairGraph x y
  apply splitPairCodes hp x y goal
    (memberToChoices codes (pairTerm x y) (selectedLiteralMember codes (pairTerm x y) atCode))
  exact use

private theorem queryAtKnownHead (code : Nat) (x f bit : OTerm α)
    (head : D B Γ (unary headCode f x))
    (cmp : D B Γ (programGraph equalityTest bit ![f,numeral code])) :
    D B Γ (unary (rankQuery code) bit x) := by
  apply compositionValue equalityTest ![headCode,literal 1 code] bit ![x] ![f,numeral code] cmp
  exact fun j => Fin.cases head (Fin.cases (literalGraph code ![x]) (fun i => Fin.elim0 i)) j

private theorem rankOnHead (rows : List (Nat × Nat)) (x : OTerm α) (f n : Nat)
    (head : D B Γ (unary headCode (numeral f) x))
    (hit : (f,n) ∈ rows) (consistent : ∀ p ∈ rows, p.1 = f → p.2 = n) :
    D B Γ (unary (rankDispatch rows) (numeral n) x) := by
  induction rows with
  | nil => cases hit
  | cons p rest ih =>
    obtain ⟨code,k⟩ := p
    by_cases same : f = code
    · subst code
      have rankEq : k = n := consistent (f,k) List.mem_cons_self rfl
      have yes := queryAtKnownHead f x (numeral f) (suc z) head (equalitySelf (numeral f))
      have value := successorBranchIntro (rankQuery f) (rankDispatch rest) (literal 1 k)
        (numeral k) z ![x] yes (literalGraph k ![x])
      simpa only [rankDispatch,unary,rankEq] using value
    · have unequal : D B Γ (eqn (numeral f) (numeral code : OTerm α)).not :=
        ⟨Derivation.implicationIntroduction (numeralNeApply f code same
          (Derivation.hypothesis List.mem_cons_self))⟩
      have no := queryAtKnownHead code x (numeral f) z head (equalityReject _ _ unequal)
      have found : (f,n) ∈ rest := by
        rcases List.mem_cons.mp hit with equal | tail
        · exact (same (congrArg Prod.fst equal)).elim
        · exact tail
      have lower := ih found (fun p hp => consistent p (List.mem_cons_of_mem _ hp))
      exact zeroBranchIntro (rankQuery code) (rankDispatch rest) (literal 1 k) (numeral n) ![x] no lower

private theorem rankAtAdmittedHead (S : Spine.Signature) (K : List Ty) (x : OTerm α)
    (f : Head) (n : Nat) (allowed : HeadInWindow S K f) (classRank : Spine.classRank S f = some n)
    (read : D B Γ (unary headCode (numeral (encodeHead f)) x)) :
    D B Γ (unary (headRank S K) (numeral n) x) := by
  have actual : rank S.entries (encodeHead f) = some n := by
    rw [exact_ExactClassRank S f,classRank]
  have member : encodeHead f ∈ (fixed S K).window.2 := by
    rw [← List.contains_iff_mem]
    change (window S K).2.contains (encodeHead f) = true
    rw [exact_WindowConstants.2]
    exact (exact_HeadBit S K f).mpr allowed
  apply rankOnHead (rankTable S K) x (encodeHead f) n read
  · exact List.mem_filterMap.mpr ⟨encodeHead f,member,by simp [actual]⟩
  · intro p hp sameCode
    obtain ⟨v,_,generated⟩ := List.mem_filterMap.mp hp
    have first : v = p.1 := by
      cases hr : rank S.entries v with
      | none => simp [hr] at generated
      | some k =>
        have same : (v,k) = p := by simpa only [hr,Option.map_some,Option.some.injEq] using generated
        exact congrArg Prod.fst same
    rw [first,sameCode,actual] at generated
    exact (congrArg Prod.snd (Option.some.inj generated)).symm

theorem exact_OpenConstructorRanksAtExchangedHeads : OpenConstructorRanksAtExchangedHeads := by
  intro S K B α Γ x y f g goal headX headY held use
  apply exact_OpenLexicalHeadPairCases (fixed S K).equivalentHeads B α Γ f g goal held
  intro a b occurs Δ keep left right
  change (a,b) ∈ pairs S K at occurs
  obtain ⟨u,used,fromU⟩ := List.mem_flatMap.mp occurs
  obtain ⟨v,related,encoded⟩ := List.mem_map.mp fromU
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj encoded.symm
  obtain ⟨next,rankEq⟩ := List.mem_filter.mp related
  have sameRank : Spine.classRank S u = Spine.classRank S v := of_decide_eq_true rankEq
  have admittedU := (exact_AdmittedHeadEnumeration S K).2 u |>.mp used
  have admittedV := (exact_AdmittedHeadEnumeration S K).2 v |>.mp next
  obtain ⟨n,codeU⟩ := admittedU.1
  have codeV := sameRank.symm.trans codeU
  have readX := outputTransport headCode f (numeral (encodeHead u)) ![x] left
    (headX.map (Derivation.weakening keep))
  have readY := outputTransport headCode g (numeral (encodeHead v)) ![y] right
    (headY.map (Derivation.weakening keep))
  exact use Δ (numeral n) keep (rankAtAdmittedHead S K x u n admittedU codeU readX)
    (rankAtAdmittedHead S K y v n admittedV codeV readY)

#print axioms exact_OpenLexicalHeadPairCases
#print axioms exact_OpenConstructorRanksAtExchangedHeads

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRankProofV1
