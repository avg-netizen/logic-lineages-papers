module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Proof of the frozen `NonNeutralLambdaShapeFromCases`
(`Paper16AccessibilityMilestoneLambdaShapeTargetsV2`; Fable D, 28 November 2026): in each case
of the shape split the head cell of the least representative is the numeral of the case's tag
(`canonicalCell` and the packing equation); the failed neutral test gives head cell 2
(`lambdaHeaderOfNotNeutral`); functionality of the head-cell program leaves only the case
`(2, 2)`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.SourcePresentation ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt layout)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource rawHeader)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody takeUnary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (lambdaHeaderOfNotNeutral)
open Paper16AccessibilityMilestoneLambdaShapeTargetsV2

attribute [local irreducible] programGraph

theorem exact_NonNeutralLambdaShapeFromCases : NonNeutralLambdaShapeFromCases := by
  intro S K W A c Q cases α Γ q goal held notNeutral use
  let B := sourceBody A.presentation c
  apply cases α Γ q goal held
  intro tag arity listed β j Δ ctx ty k fields keep report window least header len reports same
  have notNeutral' := renameInto notNeutral j Δ keep
  change Nonempty (Derivation B Δ ((atom neutralSource q).relabel j).not) at notNeutral'
  rw [atomRename] at notNeutral'
  obtain ⟨shell⟩ := report
  have shell' : Derivation B Δ (unary addressGood (suc z) (q.relabel j) ⊓
      (unary rawContext ctx (q.relabel j) ⊓ (unary rawResult ty (q.relabel j) ⊓
        unary rawLeast k (q.relabel j)))) := shell
  have good : Nonempty (Derivation B Δ (unary addressGood (suc z) (q.relabel j))) :=
    ⟨Derivation.conjunctionLeft shell'⟩
  have leastReport : Nonempty (Derivation B Δ (unary rawLeast k (q.relabel j))) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight shell'))⟩
  have lambdaHead : Nonempty (Derivation B Δ (unary cellHead (numeral 2) k)) :=
    takeUnary cellHead rawLeast (numeral 2) (q.relabel j) k
      (lambdaHeaderOfNotNeutral (q.relabel j) good notNeutral') leastReport
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral tag) (packedBody fields)
  have atLiteral : Nonempty (Derivation B Δ
      (programGraph cellHead (numeral tag) ![rawCons (numeral tag) (packedBody fields)])) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  obtain ⟨sameProof⟩ := same
  have tagHead : Nonempty (Derivation B Δ (unary cellHead (numeral tag) k)) :=
    headTransport cellHead (numeral tag) (rawCons (numeral tag) (packedBody fields)) k ![]
      ⟨symm sameProof⟩ atLiteral
  obtain ⟨clash⟩ := valueUnique cellHead (numeral 2) (numeral tag) ![k] lambdaHead tagHead
  by_cases isLambda : tag = 2
  · subst isLambda
    have two : arity = 2 := by simpa [layout] using listed
    subst two
    rcases fields with _ | ⟨dom, _ | ⟨body, _ | ⟨extra, rest⟩⟩⟩ <;> simp at len
    exact use β j Δ ctx ty k dom body keep ⟨shell⟩ window least header ⟨sameProof⟩
  · exact ⟨Derivation.explosion (numeralNeApply 2 tag (fun e => isLambda e.symm) clash)⟩

#print axioms exact_NonNeutralLambdaShapeFromCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeProofV2
