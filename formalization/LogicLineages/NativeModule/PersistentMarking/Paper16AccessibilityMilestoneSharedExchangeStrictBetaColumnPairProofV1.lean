module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `ec1191eac1708c3b6bc449d14330ea412c786dde29e60ae12d3fc1cc00b9b299`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

theorem exact_OpenTypedBetaColumnPair : OpenTypedBetaColumnPair := by
  intro Q U M existsImage matrixAt B α Γ ctx dom cod arg a b goal argQ aQ bQ use
  apply existsImage B α Γ ctx dom cod arg a goal argQ aQ
  intro β j Δ left keep leftU leftQ
  have arg₁ : D B Δ (windowAt Q (ctx.relabel j) (dom.relabel j) (arg.relabel j)) := by
    simpa only [windowRename] using renameInto argQ j Δ keep
  have body₁ : D B Δ (windowAt Q (rawCons (dom.relabel j) (ctx.relabel j)) (cod.relabel j) (b.relabel j)) := by
    simpa only [windowRename,rawConsRename] using renameInto bQ j Δ keep
  apply existsImage B β Δ
    (ctx.relabel j) (dom.relabel j) (cod.relabel j) (arg.relabel j) (b.relabel j)
    (goal.relabel j) arg₁ body₁
  intro γ k Ω right retain rightU rightQ
  let m := k ∘ j
  have keepBoth : ∀ f ∈ Γ, f.relabel m ∈ Ω := by
    intro f hf
    simpa only [m,formulaRelabelComposition] using retain (f.relabel j) (keep f hf)
  have leftU' : G B Ω U (suc (left.relabel k)) ![arg.relabel m,a.relabel m] := by
    simpa only [G,m,programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] using
      renameInto leftU k Ω retain
  have rightU' : G B Ω U (suc right) ![arg.relabel m,b.relabel m] := by
    simpa only [m,Term.relabel_relabel] using rightU
  have leftQ' : D B Ω (windowAt Q (ctx.relabel m) (cod.relabel m) (left.relabel k)) := by
    simpa only [m,windowRename,Term.relabel_relabel] using renameInto leftQ k Ω retain
  have rightQ' : D B Ω (windowAt Q (ctx.relabel m) (cod.relabel m) right) := by
    simpa only [m,Term.relabel_relabel] using rightQ
  have leftMatrix : D B Ω (matrixColumnReport true M (arg.relabel m) z (a.relabel m) (left.relabel k)) :=
    matrixAt B γ Ω (arg.relabel m) (a.relabel m) (left.relabel k) leftU'
  have rightMatrix : D B Ω (matrixColumnReport true M (arg.relabel m) z (b.relabel m) right) :=
    matrixAt B γ Ω (arg.relabel m) (b.relabel m) right rightU'
  have out := use γ m Ω (left.relabel k) right keepBoth leftQ' rightQ' leftU' rightU' leftMatrix rightMatrix
  simpa only [m,formulaRelabelComposition] using out

#print axioms exact_OpenTypedBetaColumnPair

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairProofV1
