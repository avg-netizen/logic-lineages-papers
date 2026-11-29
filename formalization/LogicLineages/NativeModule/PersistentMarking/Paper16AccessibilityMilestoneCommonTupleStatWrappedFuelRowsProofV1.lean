module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof

/-! Frozen target7e25bdfea68e3ead244881d4c79a75d1fb7788f47e2346cf28e529f7ee0abed7. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (recursionZeroValue projectionValue compositionValue successorValue)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (successorWeak)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frontOne (a b : OTerm α) :
    (Fin.cons a (![b] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun noIndex => Fin.elim0 noIndex)) i
private theorem frontTwo (a b c : OTerm α) :
    (Fin.cons a (Fin.cons b (![c] : Fin 1 → OTerm α)) : Fin 3 → OTerm α) = ![a,b,c] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun noIndex => Fin.elim0 noIndex))) i

private theorem baseGraph (cap : OTerm α) :
    D B Γ (programGraph wrappedFuelBase (rootWitnessTerm (markPayload (suc cap))) ![cap]) := by
  let nil : Program 1 := constantZero 1
  let tail : Program 1 := consOf .succ nil
  let mark : Program 1 := consOf nil tail
  let outer : Program 1 := consOf mark nil
  have zero : D B Γ (programGraph nil z ![cap]) := constantZeroValue ![cap]
  have tailRun : D B Γ (programGraph tail (rawCons (suc cap) z) ![cap]) :=
    consOfGraph .succ nil (suc cap) z ![cap] (successorValue ![cap]) zero
  have markRun : D B Γ (programGraph mark (markPayload (suc cap)) ![cap]) := by
    simpa only [markPayload,packedBody] using
      consOfGraph nil tail z (rawCons (suc cap) z) ![cap] zero tailRun
  have outerRun : D B Γ (programGraph outer (rawCons (markPayload (suc cap)) z) ![cap]) :=
    consOfGraph mark nil (markPayload (suc cap)) z ![cap] markRun zero
  simpa only [wrappedFuelBase,nil,tail,mark,outer,rootWitnessTerm] using
    consOfGraph nil outer z (rawCons (markPayload (suc cap)) z) ![cap] zero outerRun

theorem exact_OpenStatWrappedFuelZero : OpenStatWrappedFuelZero := by
  intro B α Γ cap
  simpa only [wrappedFuelLoop,frontOne] using
    (recursionZeroValue (body := B) (Gamma := Γ) wrappedFuelBase wrappedFuelStep
      (rootWitnessTerm (markPayload (suc cap))) ![cap] (baseGraph cap))

theorem exact_OpenStatWrappedFuelStep : OpenStatWrappedFuelStep := by
  intro B α Γ n cap prior held
  let xs : Fin 3 → OTerm α := ![n,prior,cap]
  have tail : D B Γ (programGraph (consOf (.projection 1) (constantZero 3)) (rawCons prior z) xs) :=
    consOfGraph (.projection 1) (constantZero 3) prior z xs (projectionValue 1 xs) (constantZeroValue xs)
  have step : D B Γ (programGraph wrappedFuelStep (lambdaWitnessTerm prior) xs) := by
    simpa only [wrappedFuelStep,lambdaWitnessTerm,packedBody] using
      consOfGraph (literal 3 1) (consOf (.projection 1) (constantZero 3))
        (SourceComputabilityFormulaSupportProof.numeral 1) (rawCons prior z) xs (literalGraph 1 xs) tail
  have previous : D B Γ (programGraph (.recursion wrappedFuelBase wrappedFuelStep) prior (Fin.cons n ![cap])) := by
    simpa only [wrappedFuelLoop,frontOne] using held
  have next : D B Γ (programGraph wrappedFuelStep (lambdaWitnessTerm prior) (Fin.cons n (Fin.cons prior ![cap]))) := by
    simpa only [frontTwo,xs] using step
  have actual : D B Γ (programGraph (.recursion wrappedFuelBase wrappedFuelStep)
      (lambdaWitnessTerm prior) (Fin.cons (suc n) ![cap])) := by
    unfold programGraph at previous next ⊢
    exact recursionSuccessorIntroduction (n := 1) Γ (OrdinaryArithmetic.graphFormula wrappedFuelBase)
      (OrdinaryArithmetic.graphFormula wrappedFuelStep) (lambdaWitnessTerm prior) n prior ![cap] previous next
  simpa only [wrappedFuelLoop,frontOne] using actual

theorem wrappedFuelBaseWeak (h H : OTerm α) (bounded : D B Γ (ltF h (suc H))) :
    D B Γ (ltF (rootWitnessTerm (markPayload (suc h))) (suc (rootWitnessTerm (markPayload (suc H))))) := by
  have zero : D B Γ (ltF (z : OTerm α) (suc z)) := ⟨equalToNext (refl z)⟩
  have labels : D B Γ (ltF (suc h) (suc (suc H))) := by
    simpa only [ID1Completion.InternalPairingSumBounds.weakBound,ID1Completion.InternalLessThan.strictLess] using
      successorWeak h H bounded
  have last := exact_OpenSparseConsWeak B α Γ (suc h) (suc H) z z labels zero
  have mark := exact_OpenSparseConsWeak B α Γ z z (rawCons (suc h) z) (rawCons (suc H) z) zero last
  have outer := exact_OpenSparseConsWeak B α Γ (markPayload (suc h)) (markPayload (suc H)) z z
    (by simpa only [markPayload,packedBody] using mark) zero
  simpa only [rootWitnessTerm] using exact_OpenSparseConsWeak B α Γ z z
    (rawCons (markPayload (suc h)) z) (rawCons (markPayload (suc H)) z) zero outer

theorem wrappedFuelStepWeak (a b : OTerm α) (bounded : D B Γ (ltF a (suc b))) :
    D B Γ (ltF (lambdaWitnessTerm a) (suc (lambdaWitnessTerm b))) := by
  have zero : D B Γ (ltF (z : OTerm α) (suc z)) := ⟨equalToNext (refl z)⟩
  have one : D B Γ (ltF (SourceComputabilityFormulaSupportProof.numeral 1 : OTerm α)
    (suc (SourceComputabilityFormulaSupportProof.numeral 1))) := ⟨equalToNext (refl _)⟩
  have inner := exact_OpenSparseConsWeak B α Γ a b z z bounded zero
  simpa only [lambdaWitnessTerm,packedBody] using exact_OpenSparseConsWeak B α Γ
    (SourceComputabilityFormulaSupportProof.numeral 1) (SourceComputabilityFormulaSupportProof.numeral 1)
    (rawCons a z) (rawCons b z) one inner

theorem exact_OpenActualWrappedWitnessFuel : OpenActualWrappedWitnessFuel := by
  intro B α Γ cap out loop
  apply compositionValue wrappedFuelLoop (![.projection 0,.projection 0] : Fin 2 → Program 1)
    out ![cap] ![cap,cap] loop
  intro i
  exact Fin.cases (projectionValue 0 ![cap])
    (Fin.cases (projectionValue 0 ![cap]) (fun noIndex => Fin.elim0 noIndex)) i
#print axioms exact_OpenStatWrappedFuelZero
#print axioms exact_OpenStatWrappedFuelStep
#print axioms wrappedFuelBaseWeak
#print axioms wrappedFuelStepWeak
#print axioms exact_OpenActualWrappedWitnessFuel
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
