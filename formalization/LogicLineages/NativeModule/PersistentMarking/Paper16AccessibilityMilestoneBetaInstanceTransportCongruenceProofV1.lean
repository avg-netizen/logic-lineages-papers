module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1 (exact_ParametricLeastObservation)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1

attribute [local irreducible] programGraph

theorem exact_BetaObservationIntro : BetaObservationIntro := by
  intro U L B α Γ f ctx dom cod a body r k bodyReport rawRun result
  let xs : Fin 5 → OTerm α := ![f,ctx,dom,cod,a]
  let bodySlot : Program 5 := .composition (field 1) ![.projection 0]
  have read : Nonempty (Derivation B Γ (programGraph bodySlot body xs)) := by
    apply compositionValue (field 1) ![.projection 0] body xs ![f] bodyReport
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  have selected : Nonempty (Derivation B Γ (programGraph (singletonOutput U) (suc r) xs)) := by
    apply compositionValue U ![.projection 4,bodySlot] (suc r) xs ![a,body] rawRun
    intro i
    exact Fin.cases (projectionValue 4 xs) (Fin.cases read (fun j => Fin.elim0 j)) i
  let raw : Program 5 := .composition predOne ![singletonOutput U]
  have payload : Nonempty (Derivation B Γ (programGraph raw r xs)) := by
    apply compositionValue predOne ![singletonOutput U] r xs ![suc r] (exact_OpenPredOneSuccessor r)
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  let leastCall : Program 5 := .composition L ![.projection 1,.projection 3,raw]
  have leastFound : Nonempty (Derivation B Γ (programGraph leastCall (suc k) xs)) := by
    apply compositionValue L ![.projection 1,.projection 3,raw] (suc k)
      xs ![ctx,cod,r] result
    intro i
    exact Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue 3 xs)
      (Fin.cases payload (fun j => Fin.elim0 j))) i
  exact successorBranchIntro (singletonOutput U) (constantZero 5) leastCall
    (suc k) r xs selected leastFound

theorem exact_BetaObservationSwap : BetaObservationSwap := by
  intro U L B α Γ f ctx dom cod a value
  let xs : Fin 5 → OTerm α := ![a,ctx,dom,cod,f]
  let ys : Fin 5 → OTerm α := ![f,ctx,dom,cod,a]
  let permutation : Fin 5 → Program 5 :=
    ![.projection 4,.projection 1,.projection 2,.projection 3,.projection 0]
  have projections (i : Fin 5) : Nonempty (Derivation B Γ (programGraph (permutation i) (ys i) xs)) :=
    Fin.cases (projectionValue 4 xs) (Fin.cases (projectionValue 1 xs)
      (Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs)
        (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j))))) i
  exact ⟨fun h => compositionValue (functionObserver U L) permutation value xs ys h projections,
    fun h => compositionRecover (functionObserver U L) permutation value xs ys h projections⟩

theorem exact_CanonicalBetaObservation : CanonicalBetaObservation := by
  intro C E s U L B α Γ ctx dom cod f fn a arg value observed functionLaw fnLeast argumentLaw argLeast
  obtain ⟨before⟩ := observed
  obtain ⟨fLaw⟩ := functionLaw
  obtain ⟨aLaw⟩ := argumentLaw
  have canonFn := exact_ParametricLeastObservation C E s (functionObserver U L) B α Γ
    ctx (rawCons dom cod) dom cod a f fn value ⟨Derivation.conjunctionIntroduction fLaw before⟩ fnLeast
  obtain ⟨turn⟩ := (exact_BetaObservationSwap U L B α Γ fn ctx dom cod a value).1 canonFn
  have canonArg := exact_ParametricLeastObservation C E s (argumentObserver U L) B α Γ
    ctx dom dom cod fn a arg value ⟨Derivation.conjunctionIntroduction aLaw turn⟩ argLeast
  exact (exact_BetaObservationSwap U L B α Γ fn ctx dom cod arg value).2 canonArg

#print axioms exact_BetaObservationIntro
#print axioms exact_BetaObservationSwap
#print axioms exact_CanonicalBetaObservation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1
