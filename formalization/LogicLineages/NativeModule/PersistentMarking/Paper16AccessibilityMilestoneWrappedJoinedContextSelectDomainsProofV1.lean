module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof

/-! Frozen target 16f53d18. Numerical computation is restricted to literal
type/domain codes. Every inequality involving a raw operand is derived in
the given original object body. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectDomainsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalMultiplicationLawsProof (mulZero mulSucc mulSubst congAddRight)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft rightSuccessor strictTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z varBind)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm refl congSuc congTerm addZero addSucc)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneWrappedJoinedContextSelectFieldsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
  (rawSelectApplyTerm rawSelectOwnerTerm rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Spine (ArrowPrefix)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def numeralAdd (a b : Nat) : Derivation B Γ
    (eqn (OrdinaryArithmetic.addTerm (numeral a) (numeral b)) (numeral (a+b))) := by
  induction b with
  | zero => exact addZero (numeral a)
  | succ b ih => exact trans (addSucc (numeral a) (numeral b)) (congSuc ih)

private def numeralMul (a b : Nat) : Derivation B Γ
    (eqn (OrdinaryArithmetic.mulTerm (numeral a) (numeral b)) (numeral (a*b))) := by
  induction b with
  | zero => exact mulZero (numeral a)
  | succ b ih =>
    exact trans (mulSucc (numeral a) (numeral b))
      (trans (congAddRight (numeral a) ih) (numeralAdd (a*b) a))

private def numeralPair (a b : Nat) : Derivation B Γ
    (eqn (pairTerm (numeral a) (numeral b)) (numeral (NumberedWindowPairAlgorithm.pair a b))) := by
  let template : OTerm (α ⊕ Fin 1) := OrdinaryArithmetic.mulTerm (.var (.inr 0)) (.var (.inr 0))
  have square := congTerm template (numeralAdd (B := B) (Γ := Γ) a b)
  simp only [template,mulSubst,varBind] at square
  exact trans (congAddRight (numeral a) square)
    (trans (congAddRight (numeral a) (numeralMul (a+b) (a+b)))
      (numeralAdd ((a+b)*(a+b)) a))

private theorem packBelowArrow (domains : List Ty) (τ : Ty) :
    pack (domains.map encodeTy) ≤ encodeTy (ArrowPrefix domains τ) := by
  induction domains with
  | nil => exact Nat.zero_le _
  | cons σ rest ih =>
    let a := encodeTy σ
    let b := pack (rest.map encodeTy)
    let c := encodeTy (ArrowPrefix rest τ)
    change NumberedWindowPairAlgorithm.pair a b + 1 ≤
      NumberedWindowArithmeticPair.pair a c + 1
    have sum : a+b ≤ a+c := Nat.add_le_add_left ih a
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul sum sum) a) 1

private theorem numeralWeak (a b : Nat) (le : a ≤ b) :
    D B Γ (ltF (numeral a) (suc (numeral b))) := by
  let gap := b - a
  have same : a + (gap+1) = b+1 := by dsimp [gap]; omega
  apply actualOriginalOrderIntroduction B α Γ (numeral a) (suc (numeral b)) (numeral gap)
  rw [onEquality]
  have row := numeralAdd (B := B) (α := α) (Γ := Γ) a (gap+1)
  rw [same] at row
  exact ⟨row⟩

private theorem applicationFunctionBound (σ τ : Ty) (fn arg : OTerm α) :
    D B Γ (ltF fn (rawSelectApplyTerm σ τ fn arg)) := by
  let dom : OTerm α := numeral (encodeTy σ)
  let cod : OTerm α := numeral (encodeTy τ)
  let t := rawCons arg z
  let u := rawCons fn t
  let v := rawCons cod u
  let p := rawCons dom v
  have fnU := (exact_OpenRawConsBounds B α Γ fn t).1
  have uV := (exact_OpenRawConsBounds B α Γ cod u).2
  have vP := (exact_OpenRawConsBounds B α Γ dom v).2
  have outer := (exact_OpenRawConsBounds B α Γ (numeral 6) p).2
  exact strictTrans fn p (rawCons (numeral 6) p)
    (strictTrans fn v p (strictTrans fn u v fnU uV) vP) outer

private theorem prefixSeedBound (f label bs es : OTerm α) (τ : Ty) (domains : List Ty) :
    ∀ fn : OTerm α, D B Γ (ltF fn (suc (rawSelectPrefixTerm f label bs es τ fn domains))) := by
  induction domains with
  | nil => intro fn; exact ⟨equalToNext (refl fn)⟩
  | cons σ rest ih =>
    intro fn
    let arg := rawSelectOwnerTerm f label bs es σ
    let application := rawSelectApplyTerm σ (ArrowPrefix rest τ) fn arg
    have first := applicationFunctionBound (B := B) (Γ := Γ) σ (ArrowPrefix rest τ) fn arg
    exact weakTrans fn application _ (rightSuccessor _ _ first) (ih application)

theorem exact_OpenSelectPrefixDomainsBound : OpenSelectPrefixDomainsBound := by
  intro B α Γ f label bs es picked τ domains
  cases domains with
  | nil => exact ⟨zeroLessSuccessor picked⟩
  | cons σ rest =>
    let a := encodeTy σ
    let b := pack (rest.map encodeTy)
    let c := encodeTy (ArrowPrefix rest τ)
    let dom : OTerm α := numeral a
    let cod : OTerm α := numeral c
    let arg := rawSelectOwnerTerm f label bs es σ
    let small := rawCons dom (numeral b)
    let tail := rawCons cod (rawCons picked (rawCons arg z))
    let body := rawCons dom tail
    let application := rawSelectApplyTerm σ (ArrowPrefix rest τ) picked arg
    have first : D B Γ (ltF (numeral b) (suc cod)) := numeralWeak b c (packBelowArrow rest τ)
    have second := (exact_OpenRawConsBounds B α Γ cod (rawCons picked (rawCons arg z))).1
    have smallBody : D B Γ (ltF small (suc body)) :=
      exact_OpenSparseConsWeak B α Γ dom dom (numeral b) tail
        ⟨equalToNext (refl dom)⟩ (weakTrans _ cod tail first (rightSuccessor _ _ second))
    have bodyApp : D B Γ (ltF body application) :=
      (exact_OpenRawConsBounds B α Γ (numeral 6) body).2
    have last := prefixSeedBound (B := B) (Γ := Γ) f label bs es τ rest application
    obtain ⟨bound⟩ := weakTrans small application _
      (weakTrans small body application smallBody (rightSuccessor _ _ bodyApp)) last
    exact ⟨orderLeft _ (congSuc (numeralPair a b)) bound⟩

#print axioms exact_OpenSelectPrefixDomainsBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectDomainsProofV1
