module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! The same installed stack programs with actual frame admission.
Frozen target SHA-256 `8a487cf28f1fe9c3a07119aa92dce433a15440b51284912a6888e0b93bd9a598`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (packedArity)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstancePositive)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput stackInstance)
open Paper16AccessibilityMilestoneStructuralStackProofV2 (exact_ConcreteStackBoundaryRows)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_AdmittedStackBoundary : AdmittedStackBoundary := by
  intro S K W A c seed head argument
  obtain ⟨free,bottom,empty,bound⟩ :=
    exact_ConcreteStackBoundaryRows S K W A c (admittedFrameCore A.scalar A.least seed) head argument
  exact ⟨free,bottom,empty,bound⟩

private theorem firstSlot (P : Program 1) (frame q r out : OTerm α) :
    G B Γ (atInput P 0) out ![frame,q,r] ↔ G B Γ P out ![frame] := by
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  have pg (i : Fin 1) : G B Γ (.projection 0) ((![frame] : Fin 1 → OTerm α) i) xs := by
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  exact ⟨fun h => compositionRecover P (fun _ : Fin 1 => .projection 0) out xs ![frame] h pg,
    fun h => compositionValue P (fun _ : Fin 1 => .projection 0) out xs ![frame] h pg⟩

theorem exact_AdmittedFrameInstance : AdmittedFrameInstance := by
  intro scalar least seed B α Γ src dst bare q r frame
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  let p := atInput (admittedFrame scalar) 0
  let core := frameInstanceCore least (cursorSeed seed)
  let prev := exact_FrameInstancePositive scalar core B α Γ src dst bare q r
  let next := exact_FrameInstancePositive scalar (admittedFrameCore scalar least seed) B α Γ src dst bare q r
  have wire := firstSlot (B := B) (Γ := Γ) (admittedFrame scalar) frame q r (suc z)
  constructor
  · intro h
    obtain ⟨new,guard⟩ := next.mp h
    obtain ⟨coreReports⟩ := conjunctionRecover p core xs new
    obtain ⟨shapeReports⟩ := conjunctionRecover (exactBody 3) (checkedFrame scalar) ![frame]
      (wire.mp ⟨Derivation.conjunctionLeft coreReports⟩)
    exact ⟨⟨Derivation.conjunctionRight shapeReports⟩,prev.mpr ⟨⟨Derivation.conjunctionRight coreReports⟩,guard⟩⟩
  · rintro ⟨valid,h⟩
    obtain ⟨computation,guard⟩ := prev.mp h
    have shape : G B Γ (exactBody 3) (suc z) ![frame] := packedArity [src,dst,bare]
    have checked : G B Γ (admittedFrame scalar) (suc z) ![frame] :=
      conjunctionAccept (exactBody 3) (checkedFrame scalar) ![frame] shape valid
    exact next.mpr ⟨conjunctionAccept p core xs (wire.mpr checked) computation,guard⟩

#print axioms exact_AdmittedStackBoundary
#print axioms exact_AdmittedFrameInstance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1

