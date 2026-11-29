module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Read the actual native cons code from the original sparse parse.
Frozen target SHA-256 `8c73caca7c91a82ed9f4341987936fa7e10dbd053b37685a2fd6c71ede55629a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique outputTransport programRename)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (prependResult prependPayload)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenConsProof (openCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextTail)
open Paper16AccessibilityMilestoneStructuralStackParsedConsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem exactPrependPayload (head tail out : OTerm α)
    (held : Nonempty (Derivation B Γ (programGraph prependResult (suc out) ![head,suc tail]))) :
    Nonempty (Derivation B Γ (consGraph out head tail)) := by
  let xs : Fin 2 → OTerm α := ![head,suc tail]
  let ps : Fin 2 → OTerm α := ![head,tail]
  let pred : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  let fs : Fin 2 → Program 2 := ![.projection 0,pred]
  let payload : Program 2 := .composition consCode fs
  have tagged := successorBranchElim (.projection 1) (constantZero 2) prependPayload
    (suc out) tail xs (projectionValue 1 xs) held
  have raw : Nonempty (Derivation B Γ (programGraph payload out xs)) := by
    apply programCompositionCases .succ (fun _ : Fin 1 => payload) (suc out) xs _ tagged
    intro β j ys Δ keep result trace
    simp only [programRename,binaryInputsRename,sucRelabel]
    have known := valueUnique (.succ : Program 1) (suc (out.relabel j)) (suc (ys 0)) ys result (successorValue ys)
    have same := known.map (fun e => symm (cancelSuc e))
    have input : Nonempty (Derivation B Δ (programGraph payload (ys 0) ![head.relabel j,suc (tail.relabel j)])) := by
      simpa only [xs,binaryInputsRename,sucRelabel] using trace 0
    exact outputTransport payload (ys 0) (out.relabel j) ![head.relabel j,suc (tail.relabel j)] same input
  have remaining : Nonempty (Derivation B Γ (programGraph pred tail xs)) := by
    apply compositionValue predecessor (fun _ : Fin 1 => .projection 1) tail xs ![suc tail]
      (predecessorSuccessor tail)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply compositionRecover consCode fs out xs ps raw
  intro i
  exact Fin.cases (projectionValue 0 xs) (Fin.cases remaining (fun j => Fin.elim0 j)) i

theorem exact_ParsedConsScratch : ParsedConsScratch := by
  intro B α Γ entry bare code goal parserAtCons use
  apply exact_ParsedContextTail B α Γ entry bare code goal parserAtCons
  intro β j Δ scratch keep tail
  let n := rawCons (entry.relabel j) (bare.relabel j)
  let h := entry.relabel j
  let t := bare.relabel j
  have original := renameInto parserAtCons j Δ keep
  simp only [parserRename,sucRelabel,rawConsRename] at original
  obtain ⟨reading⟩ := openCons B β n h t (suc (code.relabel j)) (suc scratch)
  obtain ⟨physical⟩ := NumberedWindowInternalSparsePairGraphProof.consGraph (body := B) (Γ := Δ) h t
  obtain ⟨parsedTail⟩ := tail
  obtain ⟨rule⟩ := closedApply ⟨reading⟩ ⟨.conjunctionIntroduction physical parsedTail⟩
  have prepend := closedApply ⟨Derivation.conjunctionLeft rule⟩ original
  exact use β j Δ scratch keep ⟨parsedTail⟩ (exactPrependPayload h scratch (code.relabel j) prepend)

#print axioms exact_ParsedConsScratch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1
