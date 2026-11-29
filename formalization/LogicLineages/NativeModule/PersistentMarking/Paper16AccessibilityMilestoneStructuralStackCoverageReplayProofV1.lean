module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoverageReplayTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Keep the exact original seed pool and replace only its parser tape.
Frozen target SHA-256 `13c51f8739dcffc48baa94b5a266ebe9d9d25600b10f6d84dbf499bf6531de0b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoverageReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePackedLeast (contextOption poolAtSeed)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoverageReplayTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem onPool (C : Program 3) (s : Settings) (ctx raw vertices : OTerm α)
    (loaded : G B Γ (scratchVertices C s) vertices ![raw]) :
    G B Γ (poolAtSeed C s) vertices ![ctx,z,raw] := by
  apply compositionValue (scratchVertices C s) (fun _ : Fin 1 => .projection 2)
    vertices ![ctx,z,raw] ![raw] loaded
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 2 ![ctx,z,raw]

theorem exact_SeedCoverageRecontextualizes : SeedCoverageRecontextualizes := by
  intro C s B α Γ src dst raw parsed held ready
  let goal := coverageReport C s dst raw
  apply programCases (scratchVertices C s) ![raw] goal
  intro β j Δ vertices keep loaded
  rw [unaryInputsRename] at loaded
  let a := src.relabel j
  let b := dst.relabel j
  let q := raw.relabel j
  let count := parsed.relabel j
  let old : Fin 3 → OTerm β := ![a,z,q]
  let new : Fin 3 → OTerm β := ![b,z,q]
  have oldCover := renameInto held j Δ keep
  simp only [coverageReport,programRename,tripleInputsRename,sucRelabel,zRelabel] at oldCover
  obtain ⟨parts⟩ := conjunctionRecover contextPresent (ownSeed C s) old oldCover
  let two : Fin 2 → Program 3 := ![poolAtSeed C s,.projection 2]
  have seedRead (ctx : OTerm β) (i : Fin 2) :
      G B Δ (two i) ((![vertices,q] : Fin 2 → OTerm β) i) ![ctx,z,q] :=
    Fin.cases (onPool C s ctx q vertices loaded)
      (Fin.cases (projectionValue 2 ![ctx,z,q]) (fun k => Fin.elim0 k)) i
  have witness := compositionRecover scratchMember two (suc z) old ![vertices,q]
    ⟨Derivation.conjunctionRight parts⟩ (seedRead a)
  have sameSeed : G B Δ (ownSeed C s) (suc z) new :=
    compositionValue scratchMember two (suc z) new ![vertices,q] witness (seedRead b)
  have parsedHere := renameInto ready j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel] at parsedHere
  have valid : G B Δ contextOption (suc count) new := by
    apply compositionValue parser (fun _ : Fin 1 => .projection 0) (suc count) new ![b] parsedHere
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 new
  have context := successorBranchIntro contextOption (constantZero 3) (constantOne 3)
    (suc z) count new valid (oneConstantValue new)
  simp only [goal,coverageReport,programRename,tripleInputsRename,sucRelabel,zRelabel]
  exact conjunctionAccept contextPresent (ownSeed C s) new context sameSeed

#print axioms exact_SeedCoverageRecontextualizes

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoverageReplayProofV1
