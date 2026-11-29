module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! The exact preserved leaf laws on frozen target SHA-256
`eddfb9f790ab3dd168315f68b0c8c2376a5223c6c0be15f8c2b835b868e98d85`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveTargetsV1
open Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2 (branchZeroTail resultIsField)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableResult)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases nonzeroBranchElim addOne headerReject)

attribute [local irreducible] programGraph

theorem exact_BoundFrontKeepsStoredType : BoundFrontKeepsStoredType := by
  intro tag arity T base prior B α Γ ctx k out f seen field seenAt
  let tape : Fin 2 → ID1Completion.InternalGraphComposition.OTerm α := ![ctx,k]
  let H := onRaw (header 1 2)
  let F := programGraph H z tape
  apply byCases F
  · have no : G B (F :: Γ) H z tape := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have old := zeroBranchElim H base (boundWindowValue T) (suc out) tape no (addOne F seenAt)
    exact prior B α (F :: Γ) ctx k out f (addOne F seen) (addOne F field) old
  · have yes : Nonempty (Derivation B (F.not :: Γ) F.not) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    let read := normalize (boundWindowChecks T)
    let result := branch read (constantZero 2) variableResult
    have value := nonzeroBranchElim H base (boundWindowValue T) (suc out) tape yes (addOne F.not seenAt)
    have checked := branchZeroTail contextParsed result out tape value
    have stored := branchZeroTail read variableResult out tape checked
    exact resultIsField ctx k out f (addOne F.not field) stored

theorem exact_BoundFrontKeepsNoGroundLambda : BoundFrontKeepsNoGroundLambda := by
  intro T base prior B α Γ ctx k head held
  let tape : Fin 2 → ID1Completion.InternalGraphComposition.OTerm α := ![ctx,k]
  let H := onRaw (header 1 2)
  have different := headerReject 2 1 2 (by decide) k head
  have control : G B Γ H z tape := by
    apply compositionValue (header 1 2) (fun _ : Fin 1 => .projection (1 : Fin 2)) z tape ![k] different
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 tape
  exact prior B α Γ ctx k head
    (zeroBranchElim H base (boundWindowValue T) (suc z) tape control held)

#print axioms exact_BoundFrontKeepsStoredType
#print axioms exact_BoundFrontKeepsNoGroundLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveProofV1
