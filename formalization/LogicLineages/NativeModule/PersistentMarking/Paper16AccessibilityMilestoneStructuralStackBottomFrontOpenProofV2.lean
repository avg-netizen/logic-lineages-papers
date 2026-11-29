module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeafIntrinsicShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! Physical bottom syntax and intrinsic result at a selected context.
Frozen target SHA-256 `e471db220d6ed82542dca9655171791556dbf0e879271948614b64bc79881c80`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverTypeLeafIntrinsicShapeProof (exact_OpenCoverTypeLeafShape)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenBottomFrontWindow : OpenBottomFrontWindow := by
  intro T base body α Γ ctx ty tag parsed typed
  let raw : OTerm α := typeLeafTerm ty
  let xs : Fin 2 → OTerm α := ![ctx, raw]
  obtain ⟨_, headerYes, typeField⟩ :=
    exact_OpenCoverTypeLeafShape body α Γ ty
  have headerYes' : Nonempty (Derivation body Γ (programGraph (header 3 1) (suc z) ![raw])) :=
    headerYes
  have typeField' : Nonempty (Derivation body Γ (programGraph (field 0) ty ![raw])) := typeField
  have parsed' : Nonempty (Derivation body Γ (programGraph parser (suc tag) ![ctx])) := parsed
  have typed' : Nonempty (Derivation body Γ (programGraph T (suc z) ![ty])) := typed
  have atRaw (P : Program 1) (out : OTerm α)
      (h : Nonempty (Derivation body Γ (programGraph P out ![raw]))) :
      Nonempty (Derivation body Γ (programGraph
        (.composition P (fun _ : Fin 1 => (.projection 1 : Program 2))) out xs)) := by
    apply compositionValue P (fun _ : Fin 1 => (.projection 1 : Program 2)) out xs ![raw] h
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue (1 : Fin 2) xs
  have control : Nonempty (Derivation body Γ (programGraph (onRaw (header 3 1)) (suc z) xs)) :=
    atRaw (header 3 1) (suc z) headerYes'
  have context : Nonempty (Derivation body Γ (programGraph contextParsed (suc tag) xs)) := by
    apply compositionValue parser (fun _ : Fin 1 => (.projection 0 : Program 2)) (suc tag) xs
      ![ctx] parsed'
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue (0 : Fin 2) xs
  have guard : Nonempty (Derivation body Γ (programGraph (variableGuard T) (suc z) xs)) := by
    apply atRaw (.composition T (fun _ : Fin 1 => field 0)) (suc z)
    apply compositionValue T (fun _ : Fin 1 => field 0) (suc z) ![raw] ![ty] typed'
    intro k
    obtain rfl := Fin.eq_zero k
    exact typeField'
  have result : Nonempty (Derivation body Γ (programGraph variableResult (suc ty) xs)) := by
    apply atRaw (.composition .succ (fun _ : Fin 1 => field 0)) (suc ty)
    apply compositionValue .succ (fun _ : Fin 1 => field 0) (suc ty) ![raw] ![ty]
      (successorValue ![ty])
    intro k
    obtain rfl := Fin.eq_zero k
    exact typeField'
  change Nonempty (Derivation body Γ (programGraph
    (branch (onRaw (header 3 1)) base
      (branch contextParsed (constantZero 2)
        (branch (variableGuard T) (constantZero 2) variableResult))) (suc ty) xs))
  apply successorBranchIntro (onRaw (header 3 1)) base
    (branch contextParsed (constantZero 2)
      (branch (variableGuard T) (constantZero 2) variableResult)) (suc ty) z xs control
  apply successorBranchIntro contextParsed (constantZero 2)
    (branch (variableGuard T) (constantZero 2) variableResult) (suc ty) tag xs context
  exact successorBranchIntro (variableGuard T) (constantZero 2) variableResult (suc ty) z xs
    guard result

theorem exact_OpenBottomSyntax : OpenBottomSyntax := by
  intro TV V B α Γ ty accepted
  let raw := typeLeafTerm ty
  obtain ⟨_,shape,typeField⟩ := exact_OpenCoverTypeLeafShape B α Γ ty
  have typed := makeUnary TV (field 0) (suc z) raw ty accepted typeField
  exact successorBranchIntro (header 3 1) V (applyUnary TV (field 0)) (suc z) z ![raw] shape typed

#print axioms exact_OpenBottomFrontWindow
#print axioms exact_OpenBottomSyntax

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2
