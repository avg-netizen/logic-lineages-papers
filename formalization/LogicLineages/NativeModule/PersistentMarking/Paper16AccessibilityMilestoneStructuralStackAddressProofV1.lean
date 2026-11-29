module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof

/-! Open arithmetic laws for the physical stack address computation.
Target SHA-256 `e48b918b44fcdce2d621048029d83c3935556bfdc57b2b7945012f6cc21d84c2`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue successorValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual equalitySelf)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalOriginalOrderProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (graph3Rename)
open Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput)

attribute [local irreducible] programGraph

private abbrev G (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) {n : Nat}
    (p : Program n) (out : OTerm α) (xs : Fin n → OTerm α) :=
  Nonempty (Derivation B Γ (programGraph p out xs))

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem pairReports {n : Nat} (ps : Fin 2 → Program n) (ys : Fin 2 → OTerm α)
    (xs : Fin n → OTerm α) (left : G B Γ (ps 0) (ys 0) xs) (right : G B Γ (ps 1) (ys 1) xs) :
    ∀ i, G B Γ (ps i) (ys i) xs := by
  intro i
  exact Fin.cases left (Fin.cases right (fun z => Fin.elim0 z)) i

private theorem tripleReports {n : Nat} (ps : Fin 3 → Program n) (ys : Fin 3 → OTerm α)
    (xs : Fin n → OTerm α) (left : G B Γ (ps 0) (ys 0) xs) (middle : G B Γ (ps 1) (ys 1) xs)
    (right : G B Γ (ps 2) (ys 2) xs) :
    ∀ i, G B Γ (ps i) (ys i) xs := by
  intro i
  exact Fin.cases left (Fin.cases middle (Fin.cases right (fun z => Fin.elim0 z))) i

private theorem atInputValue (p : Program 1) (i : Fin 3) (out : OTerm α) (xs : Fin 3 → OTerm α)
    (report : G B Γ p out ![xs i]) : G B Γ (atInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] report
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem compareKnown (p q : Program 3) (e s r value expected : OTerm α)
    (actual : G B Γ p value ![e,s,r]) (fixed : G B Γ q expected ![e,s,r]) :
    G B Γ (.composition equalityTest ![p,q]) (suc z) ![e,s,r] ↔
      Nonempty (Derivation B Γ (eqn value expected)) := by
  let xs : Fin 3 → OTerm α := ![e,s,r]
  have reports := pairReports ![p,q] ![value,expected] xs actual fixed
  exact ⟨fun h => equalityOfAcceptance value expected
      (compositionRecover equalityTest ![p,q] (suc z) xs ![value,expected] h reports),
    fun h => compositionValue equalityTest ![p,q] (suc z) xs ![value,expected]
      (equalityOfEqual value expected h) reports⟩

private theorem compareOutput (p q : Program 3) (e s r expected : OTerm α)
    (fixed : G B Γ q expected ![e,s,r])
    (held : G B Γ (.composition equalityTest ![p,q]) (suc z) ![e,s,r]) :
    G B Γ p expected ![e,s,r] := by
  apply programCases p ![e,s,r] (programGraph p expected ![e,s,r])
  intro β j Δ value keep got
  rw [tripleInputsRename] at got
  rw [graph3Rename]
  have movedFixed := renameInto fixed j Δ keep
  have movedHeld := renameInto held j Δ keep
  rw [graph3Rename] at movedFixed
  simp only [graph3Rename, sucRelabel, zRelabel] at movedHeld
  have same := (compareKnown p q (e.relabel j) (s.relabel j) (r.relabel j) value
    (expected.relabel j) got movedFixed).mp movedHeld
  exact outputTransport p value (expected.relabel j) ![e.relabel j,s.relabel j,r.relabel j] same got

theorem exact_StackAddressAcceptance : StackAddressAcceptance := by
  intro least seed guard B α Γ e q r source target ty raw selected child
    targetCtx sourceCtx sourceType sourceRaw rawValue targetRaw
  let xs : Fin 3 → OTerm α := ![e,q,r]
  have eValue : G B Γ (.projection 0) e xs := projectionValue 0 xs
  have contextField := atInputValue rawContext 1 source xs sourceCtx
  have typeField := atInputValue rawResult 1 ty xs sourceType
  have sourceField := atInputValue rawLeast 1 raw xs sourceRaw
  have targetField := atInputValue rawLeast 2 child xs targetRaw
  have lexical := tripleReports ![.projection 0,atInput rawContext 1,stackTargetContext]
    ![e,source,target] xs eValue contextField targetCtx
  have substRaw : G B Γ (stackSelectedRaw seed) selected xs :=
    compositionValue seed ![.projection 0,atInput rawLeast 1] selected xs ![e,raw] rawValue
      (pairReports ![.projection 0,atInput rawLeast 1] ![e,raw] xs eValue sourceField)
  have leastArgs := tripleReports ![stackTargetContext,atInput rawResult 1,stackSelectedRaw seed]
    ![target,ty,selected] xs targetCtx typeField substRaw
  have address : G B Γ stackTargetAddress (addressTerm target ty child) xs :=
    compositionValue addressEmitter ![stackTargetContext,atInput rawResult 1,atInput rawLeast 2]
      (addressTerm target ty child) xs ![target,ty,child] (addressGraph target ty child)
      (tripleReports ![stackTargetContext,atInput rawResult 1,atInput rawLeast 2]
        ![target,ty,child] xs targetCtx typeField targetField)
  have result : G B Γ stackTargetSuccessor (suc child) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => atInput rawLeast 2)
      (suc child) xs ![child] (successorValue ![child])
    intro i
    obtain rfl := Fin.eq_zero i
    exact targetField
  have proposed : G B Γ (.projection 2) r xs := projectionValue 2 xs
  have emitted := compareKnown (.projection 2) stackTargetAddress e q r
    r (addressTerm target ty child) proposed address
  let C := stackContextCall guard
  let A := stackAddressCompare
  let L := stackLeastCompare least seed
  constructor
  · intro accepted
    obtain ⟨parts⟩ := conjunctionRecover C (conjunction A L) xs accepted
    obtain ⟨equations⟩ := conjunctionRecover A L xs ⟨Derivation.conjunctionRight parts⟩
    have leastValue := compareOutput (stackSelectedLeast least seed) stackTargetSuccessor e q r
      (suc child) result ⟨Derivation.conjunctionRight equations⟩
    exact ⟨compositionRecover guard ![.projection 0,atInput rawContext 1,stackTargetContext]
        (suc z) xs ![e,source,target] ⟨Derivation.conjunctionLeft parts⟩ lexical,
      emitted.mp ⟨Derivation.conjunctionLeft equations⟩,
      compositionRecover least ![stackTargetContext,atInput rawResult 1,stackSelectedRaw seed]
        (suc child) xs ![target,ty,selected] leastValue leastArgs⟩
  · rintro ⟨fit, equal, held⟩
    have leastValue := compositionValue least ![stackTargetContext,atInput rawResult 1,stackSelectedRaw seed]
      (suc child) xs ![target,ty,selected] held leastArgs
    have checked := (compareKnown (stackSelectedLeast least seed) stackTargetSuccessor
      e q r (suc child) (suc child) leastValue result).mpr
        ⟨ID1Completion.InternalTagArithmeticSupportProof.refl (suc child)⟩
    have valid := compositionValue guard ![.projection 0,atInput rawContext 1,stackTargetContext]
      (suc z) xs ![e,source,target] fit lexical
    exact conjunctionAccept C (conjunction A L) xs valid
      (conjunctionAccept A L xs (emitted.mpr equal) checked)

#print axioms exact_StackAddressAcceptance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressProofV1
