module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

/-! Frozen target SHA-256 9acd7f616e2b7c3cc613384301f4115b2a3cdd493b2891c523b830ca9b2c6632. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (consValue nilValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots childAddress prependSlot slotAddress)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenFAbsMapSingleton : OpenFAbsMapSingleton := by
  intro G types B α Γ ctx ty arg least inserted goal fresh one child use
  apply programCases consCode (Fin.cons fresh (Fin.cons z Fin.elim0)) goal
  intro β j Δ mapped keep rawCell
  let c := ctx.relabel j
  let a := arg.relabel j
  let key := fresh.relabel j
  let tape : Fin 3 → OTerm β := ![a,z,c]
  let P := slotAddress G types
  let next : Program 3 := .composition consCode ![P,.projection 1]
  have cellView : (fun i : Fin 2 => ((Fin.cons fresh (Fin.cons z Fin.elim0) : Fin 2 → OTerm α) i).relabel j) =
      (Fin.cons key (Fin.cons z Fin.elim0) : Fin 2 → OTerm β) := by
    funext i
    exact Fin.cases rfl (Fin.cases (zRelabel j) (fun i => Fin.elim0 i)) i
  rw [cellView] at rawCell
  have cell : D B Δ (consGraph mapped key z) := rawCell
  have childRun := renameInto child j Δ keep
  simp only [programRename,binaryInputsRename] at childRun
  have keyRun : D B Δ (programGraph P key tape) := by
    apply compositionValue (childAddress G types) ![.projection 2,.projection 0] key tape ![c,a] childRun
    intro i
    exact Fin.cases (projectionValue 2 tape) (Fin.cases (projectionValue 0 tape) (fun i => Fin.elim0 i)) i
  have step : D B Δ (programGraph next mapped tape) := by
    apply compositionValue consCode ![P,.projection 1] mapped tape (Fin.cons key (Fin.cons z Fin.elim0)) cell
    intro i
    exact Fin.cases keyRun (Fin.cases (projectionValue 1 tape) (fun i => Fin.elim0 i)) i
  let predecessor := pairTerm (numeral 3) (consTerm c (consTerm (ty.relabel j) (consTerm (least.relabel j) z)))
  have asSuc : key = suc predecessor := by
    dsimp only [key,fresh]
    rw [addressRename]
    rfl
  have successor : D B Δ (programGraph P (suc predecessor) tape) := asSuc ▸ keyRun
  have prep : D B Δ (programGraph (prependSlot G types) mapped tape) :=
    successorBranchIntro P (.projection 1) next mapped predecessor tape successor step
  have added := renameInto one j Δ keep
  simp only [consGraphRename,zRelabel] at added
  have nil := nilValue (body := B) (Gamma := Δ) (constantZero 1) (prependSlot G types) z ![c]
    (constantZeroValue ![c])
  have stepInputs : (Fin.cons a (Fin.cons z ![c]) : Fin 3 → OTerm β) = tape := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i
  have built := consValue (constantZero 1) (prependSlot G types) (inserted.relabel j) a z z mapped ![c]
    added nil (by rw [stepInputs]; exact prep)
  have listInputs : (Fin.cons (inserted.relabel j) ![c] : Fin 2 → OTerm β) = ![inserted.relabel j,c] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) i
  have mappedRun : D B Δ (programGraph (addressSlots G types) mapped ![inserted.relabel j,c]) := by
    simpa only [recGraph,addressSlots,listInputs] using built
  exact use β j Δ mapped keep mappedRun cell

#print axioms exact_OpenFAbsMapSingleton

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonProofV1
