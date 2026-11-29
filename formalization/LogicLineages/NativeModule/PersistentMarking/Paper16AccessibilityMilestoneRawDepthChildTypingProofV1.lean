module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAtomCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaAddressProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedArrowFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Type-case inversion at the actual canonical operands.
Target SHA-256 `214e5158c85cd078c87fa0b4f37a1dc9dfb71d146be9bb0e1b78a0f19cad35a0`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (equalEqn)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans sucNeZeroApply)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticAtomCodeChecks (exact_TyCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchObjectTypeCode)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedTypedArrowFieldsProof (actualArrowFields)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open Paper16AccessibilityMilestoneBetaAddressProof (exact_OpenInstalledCarrierRequestedType)
open Paper16AccessibilityMilestoneRawDepthChildTypingTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)

attribute [local irreducible] programGraph

private abbrev G (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

private theorem typeField {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (q ctx ty raw : OTerm α) (held : G B Γ (addressReport q ctx ty raw)) :
    G B Γ (unary rawResult ty q) := by
  obtain ⟨held⟩ := held
  exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight held))⟩

private theorem codeInjective :
    Function.Injective (fun τ : Ty => typeCode (formulaType τ)) := by
  intro t u same
  have lt := (exact_FormulaTypeCoding t).symm.trans (exact_DispatchObjectTypeCode (formulaType t))
  have rt := (exact_FormulaTypeCoding u).symm.trans (exact_DispatchObjectTypeCode (formulaType u))
  have enc : encodeTy t = encodeTy u := lt.trans (same.trans rt.symm)
  have decoded := exact_TyCodec.2.1 t
  rw [enc,exact_TyCodec.2.1 u] at decoded
  exact (Option.some.inj decoded).symm

theorem exact_CanonicalApplicationOperandTypes : CanonicalApplicationOperandTypes := by
  intro S K W A c τ cases α Γ q ctx ty raw dom cod f a goal x u
    resultTyped resultAddr resultEq xCarrier uCarrier use
  let B := sourceBody A.presentation c
  have actual := openResult A.probes W (formulaType τ) B α Γ q ty resultTyped
    (typeField q ctx ty raw resultAddr)
  rw [equalEqn] at actual
  obtain ⟨hTy⟩ := actual
  obtain ⟨hResult⟩ := resultEq
  have codNum : G B Γ (eqn cod (numeral (typeCode (formulaType τ)))) :=
    ⟨trans (symm hResult) hTy⟩
  have xField : G B Γ (unary rawResult (rawCons dom cod) x) :=
    typeField x ctx (rawCons dom cod) f (exact_OriginalLiteralAddressReport ctx (rawCons dom cod) f)
  have uField : G B Γ (unary rawResult dom u) :=
    typeField u ctx dom a (exact_OriginalLiteralAddressReport ctx dom a)
  apply cases α Γ x goal xCarrier
  intro ρ listed
  let P := typedOn A ρ x
  have typed : G B (P :: Γ) P := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have arrowType := openResult A.probes W (formulaType ρ) B α (P :: Γ) x (rawCons dom cod) typed
    (addOne P xField)
  cases ρ with
  | ground =>
    rw [equalEqn] at arrowType
    obtain ⟨impossible⟩ := arrowType
    exact ⟨Derivation.explosion (sucNeZeroApply impossible)⟩
  | arrow σ ρ =>
    have coordinates := actualArrowFields (formulaType σ) (formulaType ρ)
      (rawCons dom cod) dom cod arrowType (by rw [equalEqn]; exact ⟨refl _⟩)
    obtain ⟨coordinates⟩ := coordinates
    have d : G B (P :: Γ) (eqn dom (numeral (typeCode (formulaType σ)))) := by
      rw [← equalEqn]
      exact ⟨Derivation.conjunctionLeft coordinates⟩
    by_cases same : ρ = τ
    · subst ρ
      have argTyped := exact_OpenInstalledCarrierRequestedType A c cases σ u dom
        (addOne P uCarrier) (addOne P uField) d
      exact use σ listed argTyped
    · have cρ : G B (P :: Γ) (eqn cod (numeral (typeCode (formulaType ρ)))) := by
        rw [← equalEqn]
        exact ⟨Derivation.conjunctionRight coordinates⟩
      obtain ⟨cρ⟩ := cρ
      obtain ⟨cτ⟩ := addOne P codNum
      have codes : typeCode (formulaType ρ) ≠ typeCode (formulaType τ) :=
        fun h => same (codeInjective h)
      exact ⟨Derivation.explosion (numeralNeApply _ _ codes (trans (symm cρ) cτ))⟩

#print axioms exact_CanonicalApplicationOperandTypes

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingProofV1
