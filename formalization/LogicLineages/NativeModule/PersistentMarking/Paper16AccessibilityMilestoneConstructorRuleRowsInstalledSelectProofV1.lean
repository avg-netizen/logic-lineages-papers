module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor predOne)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
  (exact_SelectScopeFromCallbacks exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2 (exact_SelectReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem endpointFromLeast (L : Program 3) (side : Fin 5) (xs : Fin 5 → OTerm α) (k : OTerm α)
    (held : Nonempty (Derivation B Γ (programGraph L (suc k) ![xs 0,xs 1,xs side]))) :
    Nonempty (Derivation B Γ (programGraph (endpointAddress L side) (addressTerm (xs 0) (xs 1) k) xs)) := by
  let selected : Program 5 := .composition L ![.projection 0,.projection 1,.projection side]
  have least : Nonempty (Derivation B Γ (programGraph selected (suc k) xs)) := by
    apply compositionValue L ![.projection 0,.projection 1,.projection side]
      (suc k) xs ![xs 0,xs 1,xs side] held
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue side xs) (fun t => Fin.elim0 t))) j
  have pred : Nonempty (Derivation B Γ (programGraph predOne k ![suc k])) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have raw : Nonempty (Derivation B Γ (programGraph (afterPredecessor selected) k xs)) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro j
    obtain rfl := Fin.eq_zero j
    exact least
  apply compositionValue addressEmitter ![.projection 0,.projection 1,afterPredecessor selected]
    (addressTerm (xs 0) (xs 1) k) xs ![xs 0,xs 1,k] (addressGraph (xs 0) (xs 1) k)
  intro j
  exact Fin.cases (projectionValue 0 xs)
    (Fin.cases (projectionValue 1 xs) (Fin.cases raw (fun t => Fin.elim0 t))) j

theorem exact_InstalledSelectReduct : InstalledSelectReduct := by
  intro S K W A c P Q G oldRaw bf ef τ closed listed headEq argumentEq belowEq rawEq
    α Γ ctx ty q w r src dst payload x y typeCode context type raw before after root frame selectShape
    sourceArgs smaller
  let B := sourceBody A.presentation c
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let test := compiledSelect A.scalar A.least G K Q (chosenH A.probes W)
  rw [rawEq] at raw
  have scope := exact_SelectScopeFromCallbacks A.contextGuard A.typeGuard xs context type
  have selected := exact_RawRootAtFromReports 2 3 B α Γ ctx ty q w r payload root frame selectShape
  have accepted := ((exact_SelectRawOpen A.contextGuard A.typeGuard test oldRaw B α Γ xs).1 raw).2 scope selected
  exact exact_SelectReductFromCanonicalGate S K W A c P Q G bf ef τ closed listed
    headEq argumentEq belowEq α Γ xs x y typeCode
    (endpointFromLeast A.least 2 xs src before) (endpointFromLeast A.least 4 xs dst after)
    sourceArgs smaller accepted

#print axioms endpointFromLeast
#print axioms exact_InstalledSelectReduct

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledSelectProofV1
