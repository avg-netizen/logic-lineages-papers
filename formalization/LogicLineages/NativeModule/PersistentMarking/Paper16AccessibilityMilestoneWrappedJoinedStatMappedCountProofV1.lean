module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen c49ed799. Each actual original address-fold row either keeps
the mapped count or increments it together with the raw count. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (successorWeak)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl congSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1 (exact_OpenPoolLengthNil exact_OpenPoolLengthCons)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots prependSlot)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk mp impI andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
  (exact_AddressSlotsNilRead exact_OpenAddressSlotsCons exact_OpenPrependSlotShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}

private theorem keepTwo {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem vecOne (a : OTerm α) : (Fin.cons a Fin.elim0 : Fin 1 → OTerm α) = ![a] := by
  funext i
  exact Fin.cases rfl (fun q => Fin.elim0 q) i

private theorem moveLength (raw n : OTerm α) (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (run : D B Γ (unary poolLength n raw)) : D B Δ (unary poolLength (n.relabel j) (raw.relabel j)) := by
  simpa only [unaryRename] using renameInto run j Δ keep

private theorem retapeCount (a b u v : OTerm α) (first : D B Γ (eqn a b)) (second : D B Γ (eqn u v))
    (bound : D B Γ (ltF a (suc u))) : D B Γ (ltF b (suc v)) := by
  obtain ⟨ea⟩ := first
  obtain ⟨eu⟩ := second
  obtain ⟨lt⟩ := bound
  exact ⟨orderRight b (congSuc eu) (orderLeft (suc u) ea lt)⟩

private theorem moveLengthInput (raw other n : OTerm α) (same : D B Γ (eqn raw other))
    (run : D B Γ (unary poolLength n raw)) : D B Γ (unary poolLength n other) :=
  inputsTransport poolLength n ![raw] ![other] (fun i => Fin.cases same (fun j => Fin.elim0 j) i) run

private theorem baseRow (L : Program 3) (types : List Nat) : D B Γ (countRow L types z) := by
  apply countIntro L types z
  intro β j Δ ctx out a b _
  rw [zRelabel]
  change D B Δ ((mapCounts L types z ctx out a b).imp (ltF b (suc a)))
  apply impI
  let scope := mapCounts L types z ctx out a b :: Δ
  have own : D B scope (mapCounts L types z ctx out a b) := hyp
  have outEq := exact_AddressSlotsNilRead L types B β scope ctx out (andL own)
  have zeroRun := exact_OpenPoolLengthNil B β scope
  have aEq := valueUnique poolLength z a ![z] zeroRun (andL (andR own))
  have bEq := valueUnique poolLength z b ![z] zeroRun (moveLengthInput out z b outEq (andR (andR own)))
  exact retapeCount z b z a bEq aEq ⟨equalToNext (refl z)⟩

private theorem atPrepend (L : Program 3) (types : List Nat)
    (head ctx mappedTail out a b rawTailCount mappedTailCount : OTerm α)
    (step : D B Γ (programGraph (prependSlot L types) out ![head,mappedTail,ctx]))
    (sourceEq : D B Γ (eqn (suc rawTailCount) a))
    (targetRun : D B Γ (unary poolLength b out))
    (mappedRun : D B Γ (unary poolLength mappedTailCount mappedTail))
    (ih : D B Γ (ltF mappedTailCount (suc rawTailCount))) : D B Γ (ltF b (suc a)) := by
  apply exact_OpenPrependSlotShape L types B α Γ head mappedTail ctx out (ltF b (suc a)) step
  · intro β j Δ keep _ eq
    have bRun := moveLength out b j keep targetRun
    have tailRun := moveLength mappedTail mappedTailCount j keep mappedRun
    have bEq := valueUnique poolLength (mappedTailCount.relabel j) (b.relabel j) ![mappedTail.relabel j]
      tailRun (moveLengthInput (out.relabel j) (mappedTail.relabel j) (b.relabel j) eq bRun)
    have aEq := renameInto sourceEq j Δ keep
    simp only [eqnRelabel,sucRelabel] at aEq
    have old := renameInto ih j Δ keep
    simp only [orderRename,sucRelabel] at old ⊢
    exact retapeCount _ _ _ _ bEq aEq (rightSuccessor (mappedTailCount.relabel j) (suc (rawTailCount.relabel j)) old)
  · intro β j Δ k keep _ cell
    have bRun := moveLength out b j keep targetRun
    have tailRun := moveLength mappedTail mappedTailCount j keep mappedRun
    have bExpect := exact_OpenPoolLengthCons B β Δ (out.relabel j) (suc k) (mappedTail.relabel j)
      (mappedTailCount.relabel j) cell tailRun
    have bEq := valueUnique poolLength (suc (mappedTailCount.relabel j)) (b.relabel j) ![out.relabel j] bExpect bRun
    have aEq := renameInto sourceEq j Δ keep
    simp only [eqnRelabel,sucRelabel] at aEq
    have old := renameInto ih j Δ keep
    simp only [orderRename,sucRelabel] at old ⊢
    exact retapeCount _ _ _ _ bEq aEq (successorWeak (mappedTailCount.relabel j) (rawTailCount.relabel j) old)

set_option maxHeartbeats 950000 in
private theorem countAtCons (L : Program 3) (types : List Nat)
    (raw head tail ctx mapped a b : OTerm α) (cell : D B Γ (consGraph raw head tail))
    (prior : D B Γ (countRow L types tail)) (map : D B Γ (programGraph (addressSlots L types) mapped ![raw,ctx]))
    (sourceRun : D B Γ (unary poolLength a raw)) (targetRun : D B Γ (unary poolLength b mapped)) :
    D B Γ (ltF b (suc a)) := by
  let goal := ltF b (suc a)
  apply exact_OpenAddressSlotsCons L types B α Γ raw head tail ctx mapped goal cell map
  intro β j Δ mappedTail keep tailMap prepend
  apply programCases poolLength ![tail.relabel j] (goal.relabel j)
  intro γ k Ω rawCount stay rawTailRun
  rw [unaryInputsRename] at rawTailRun
  apply programCases poolLength ![mappedTail.relabel k] ((goal.relabel j).relabel k)
  intro δ m Ξ mappedCount carry mappedTailRun
  rw [unaryInputsRename] at mappedTailRun
  let ren := m ∘ (k ∘ j)
  let onward := m ∘ k
  let kept := keepTwo (keepTwo keep stay) carry
  let tail' := tail.relabel ren
  let ctx' := ctx.relabel ren
  let raw' := raw.relabel ren
  let head' := head.relabel ren
  let mappedTail' := mappedTail.relabel onward
  let out' := mapped.relabel ren
  let a' := a.relabel ren
  let b' := b.relabel ren
  let rcount := rawCount.relabel m
  have c := renameInto cell ren Ξ kept
  rw [consGraphRename] at c
  have history := renameInto prior ren Ξ kept
  rw [countRowRename] at history
  have atTail := moveLength ((tail.relabel j).relabel k) rawCount m carry rawTailRun
  have rawLen : D B Ξ (unary poolLength rcount tail') := by
    simpa only [rcount,tail',ren,Term.relabel_relabel,Function.comp_assoc] using atTail
  have mappedLen : D B Ξ (unary poolLength mappedCount mappedTail') := by
    simpa only [unary,mappedTail',onward,Term.relabel_relabel,vecOne] using mappedTailRun
  have same := renameInto tailMap onward Ξ (keepTwo stay carry)
  simp only [programRename,binaryInputsRename] at same
  have mapAtTail : D B Ξ (programGraph (addressSlots L types) mappedTail' ![tail',ctx']) := by
    simpa only [mappedTail',tail',ctx',onward,ren,Term.relabel_relabel,Function.comp_assoc] using same
  have before := mp (countUse L types tail' ctx' mappedTail' rcount mappedCount history)
    (andI mapAtTail (andI rawLen mappedLen))
  have recounted := exact_OpenPoolLengthCons B δ Ξ raw' head' tail' rcount c rawLen
  have sourceEq := valueUnique poolLength (suc rcount) a' ![raw'] recounted
    (moveLength raw a ren kept sourceRun)
  have next := renameInto prepend onward Ξ (keepTwo stay carry)
  simp only [programRename,tripleInputsRename] at next
  have step : D B Ξ (programGraph (prependSlot L types) out' ![head',mappedTail',ctx']) := by
    simpa only [out',head',mappedTail',ctx',ren,onward,Term.relabel_relabel,Function.comp_assoc] using next
  have done := atPrepend L types head' ctx' mappedTail' out' a' b' rcount mappedCount step sourceEq
    (moveLength mapped b ren kept targetRun) mappedLen before
  simpa only [goal,orderRename,sucRelabel,a',b',ren,Term.relabel_relabel,Function.comp_assoc] using done

private theorem consRow (L : Program 3) (types : List Nat) (raw head tail : OTerm α)
    (cell : D B Γ (consGraph raw head tail)) (prior : D B Γ (countRow L types tail)) :
    D B Γ (countRow L types raw) := by
  apply countIntro L types raw
  intro β j Δ ctx mapped a b keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have p := renameInto prior j Δ keep
  rw [countRowRename] at p
  let premise := mapCounts L types (raw.relabel j) ctx mapped a b
  change D B Δ (premise.imp (ltF b (suc a)))
  apply impI
  have own : D B (premise :: Δ) premise := hyp
  exact countAtCons L types (raw.relabel j) (head.relabel j) (tail.relabel j) ctx mapped a b
    (wk c) (wk p) (andL own) (andL (andR own)) (andR (andR own))

private theorem stepRow (L : Program 3) (types : List Nat) : D B Γ (constructors (countMotive (α := α) L types)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (countMotive (α := α) L types))
  let raw : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let premise := consGraph raw head tail
  let Ξ := Γ.map (fun f => f.relabel (Sum.inl : α → α ⊕ Fin 3))
  change D B Ξ (premise.imp ((atIndex (countMotive (α := α) L types) 2).imp
    (atIndex (countMotive (α := α) L types) 0)))
  rw [countAtIndex,countAtIndex]
  apply impI
  apply impI
  exact consRow L types raw head tail (wk hyp) hyp

theorem exact_OpenAddressSlotsCountBound : OpenAddressSlotsCountBound := by
  intro L types B α Γ ctx raw mapped a b map source target
  have base : D B Γ (atCode (countMotive (α := α) L types) z) := by
    rw [countAtCode]
    exact baseRow L types
  have actual := actualOriginalListInductionAtCode B α Γ (countMotive (α := α) L types)
    raw (andI base (stepRow L types))
  rw [countAtCode] at actual
  exact mp (countUse L types raw ctx mapped a b actual) (andI map (andI source target))

#print axioms exact_OpenAddressSlotsCountBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1
