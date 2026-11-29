module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! The actual arity-five guard opens directly at the two least reports on
its typed tape. The unchanged raw call remains available to open the root. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor literal predOne)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem makeLeastAddress (L : Program 3) (side : Fin 5) (xs : Fin 5 → OTerm α) (k : OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph L (suc k) ![xs 0,xs 1,xs side]))) :
    Nonempty (Derivation B Γ (programGraph (endpointAddress L side) (addressTerm (xs 0) (xs 1) k) xs)) := by
  let selected : Program 5 := .composition L ![.projection 0,.projection 1,.projection side]
  have run : Nonempty (Derivation B Γ (programGraph selected (suc k) xs)) := by
    apply compositionValue L ![.projection 0,.projection 1,.projection side]
      (suc k) xs ![xs 0,xs 1,xs side] h
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue side xs) (fun i => Fin.elim0 i))) j
  have pred : Nonempty (Derivation B Γ (programGraph predOne k ![suc k])) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have value : Nonempty (Derivation B Γ (programGraph (afterPredecessor selected) k xs)) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro j
    obtain rfl := Fin.eq_zero j
    exact run
  apply compositionValue addressEmitter ![.projection 0,.projection 1,afterPredecessor selected]
    (addressTerm (xs 0) (xs 1) k) xs ![xs 0,xs 1,k] (addressGraph (xs 0) (xs 1) k)
  intro j
  exact Fin.cases (projectionValue 0 xs)
    (Fin.cases (projectionValue 1 xs) (Fin.cases value (fun i => Fin.elim0 i))) j

private theorem recoverLabelGate (L : Program 3) (test : Program 2) (tag arity : Nat)
    (xs : Fin 5 → OTerm α) (src dst : OTerm α)
    (before : Nonempty (Derivation B Γ (programGraph L (suc src) ![xs 0,xs 1,xs 2])))
    (after : Nonempty (Derivation B Γ (programGraph L (suc dst) ![xs 0,xs 1,xs 4])))
    (rule : Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) (suc z) xs)))
    (guarded : Nonempty (Derivation B Γ
      (programGraph (branch (rawRootAt tag arity) (literal 5 1) (atCanonicalEndpoints L test)) (suc z) xs))) :
    Nonempty (Derivation B Γ (Accepted test (addressTerm (xs 0) (xs 1) dst) (addressTerm (xs 0) (xs 1) src))) := by
  have accepted := successorBranchElim (rawRootAt tag arity) (literal 5 1)
    (atCanonicalEndpoints L test) (suc z) z xs rule guarded
  apply compositionRecover test ![endpointAddress L 4,endpointAddress L 2] (suc z) xs
    ![addressTerm (xs 0) (xs 1) dst,addressTerm (xs 0) (xs 1) src] accepted
  intro j
  exact Fin.cases (makeLeastAddress L 4 xs dst after)
    (Fin.cases (makeLeastAddress L 2 xs src before) (fun i => Fin.elim0 i)) j

theorem exact_CanonicalLabelsFromRaw : CanonicalLabelsFromRaw := by
  intro i L slotLeast types Q raw B α Γ ctx ty q w r src dst accepted before after
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let m := canonicalMark i slotLeast types Q
  let l := canonicalLower i slotLeast types Q
  let mark := branch (rawRootAt 0 1) (literal 5 1) (atCanonicalEndpoints L m)
  let lower := branch (rawRootAt 1 0) (literal 5 1) (atCanonicalEndpoints L l)
  have outer := conjunctionRecover raw (conjunction mark lower) xs accepted
  have guards := conjunctionRecover mark lower xs (andR outer)
  exact ⟨andL outer, fun rule => recoverLabelGate L m 0 1 xs src dst before after rule (andL guards),
    fun rule => recoverLabelGate L l 1 0 xs src dst before after rule (andR guards)⟩

#print axioms exact_CanonicalLabelsFromRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2
