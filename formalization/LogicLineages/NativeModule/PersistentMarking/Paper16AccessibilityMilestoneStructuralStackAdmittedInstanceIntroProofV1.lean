module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! The admitted nonempty rule exposes the exact frame, raw result and least.
Frozen target SHA-256 `d2bdc8032165472d9eb895de859bf520c1e30006a87a9dfb2af0cde6df3671e1`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedFrameInstance)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
  (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput retainAtom stackGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tapped (p : Program 1) (i : Fin 3) (value : OTerm α) (xs : Fin 3 → OTerm α)
    (seen : G B Γ p value ![xs i]) : G B Γ (atInput p i) value xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) value xs ![xs i] seen
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem atomicGuard (test : Program 1) (frame q r : OTerm α)
    (keepAtom : G B Γ test z ![q] ∨ G B Γ test (suc z) ![r]) :
    G B Γ (retainAtom test) (suc z) ![frame,q,r] := by
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  let p := atInput test 1
  let v := atInput test 2
  rcases keepAtom with absent | kept
  · exact zeroBranchIntro p (constantOne 3) v (suc z) xs
      (tapped test 1 z xs absent) (oneConstantValue xs)
  · let goal := programGraph (retainAtom test) (suc z) xs
    apply optionGraphCases p xs goal
    · intro β j Δ _ no
      simp only [xs,tripleInputsRename] at no
      simp only [goal,xs,programRename,tripleInputsRename,sucRelabel,zRelabel]
      let tape : Fin 3 → OTerm β := ![frame.relabel j,q.relabel j,r.relabel j]
      exact zeroBranchIntro p (constantOne 3) v (suc z) tape no (oneConstantValue tape)
    · intro β j Δ prior keep yes
      simp only [xs,tripleInputsRename] at yes
      have atom := renameInto kept j Δ keep
      simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at atom
      let tape : Fin 3 → OTerm β := ![frame.relabel j,q.relabel j,r.relabel j]
      simp only [goal,xs,programRename,tripleInputsRename,sucRelabel,zRelabel]
      exact successorBranchIntro p (constantOne 3) v (suc z) prior tape yes
        (tapped test 2 (suc z) tape atom)

theorem exact_AdmittedFrameInstanceIntro : AdmittedFrameInstanceIntro := by
  intro scalar least seed B α Γ src dst bare ty q r raw image selected frame
    valid source destination scalarOut free bottom computed result
  let cursor := cursorSeed seed
  let xs : Fin 3 → OTerm α := ![frame,q,r]
  have exactGuard : G B Γ (stackGuard scalar) (suc z) xs :=
    conjunctionAccept (atInput scalar 2) _ xs (tapped scalar 2 (suc z) xs scalarOut)
      (conjunctionAccept (retainAtom freeSource) (retainAtom bottomSource) xs
        (atomicGuard freeSource frame q r free) (atomicGuard bottomSource frame q r bottom))
  have framed := (exact_FrameInstanceReports least cursor B α Γ src dst bare q r src dst ty ty
    raw selected image source destination computed).mpr
      ⟨⟨refl src⟩,⟨refl dst⟩,⟨refl ty⟩,result⟩
  have ordinary := (exact_FrameInstancePositive scalar (frameInstanceCore least cursor)
    B α Γ src dst bare q r).mpr ⟨framed,exactGuard⟩
  exact (exact_AdmittedFrameInstance scalar least seed B α Γ src dst bare q r).mpr ⟨valid,ordinary⟩

#print axioms exact_AdmittedFrameInstanceIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedInstanceIntroProofV1
