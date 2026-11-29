module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasurePermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof

/-! Reuse the same two reported sparse parsers and actual count test.
Frozen target SHA-256 `2d1614b60c64f61bbb3e5b19ab8250a8c317ce38a7ebd825ff76e311598c130c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename parserRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1 (exact_OpenRawExchangeBagCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureParserProofV1 (exact_OpenActualDenseArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasurePermutationProofV1
  (exact_OpenDenseArgumentFoldPermutation)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV1 (denseArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImageUnaryRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def foldQueries (p : Program 1) : Fin 2 → Program 2 := fun i =>
  .composition p (fun _ : Fin 1 => .projection i)

private theorem withParsers (F : Program 1) (a b left right m n : OTerm α)
    (leftParse : D B Γ (parserGraph (suc left) a))
    (rightParse : D B Γ (parserGraph (suc right) b))
    (bagged : D B Γ (programGraph permutation (suc z) ![left,right]))
    (ml : D B Γ (unary (actualArgsMeasure F) m a))
    (mr : D B Γ (unary (actualArgsMeasure F) n b)) :
    D B Γ (eqn m n) := by
  let M := denseArgsMeasure F
  apply queryCases (foldQueries M) ![left,right] (eqn m n)
  intro β j ys Δ keep graphs
  let l := left.relabel j
  let r := right.relabel j
  let xs : Fin 2 → OTerm β := ![l,r]
  simp only [binaryInputsRename] at graphs
  have dl := unaryRecover M (.projection 0) (ys 0) l xs (graphs 0) (projectionValue 0 xs)
  have dr := unaryRecover M (.projection 1) (ys 1) r xs (graphs 1) (projectionValue 1 xs)
  have lp := exchangeImageFork j Δ keep leftParse
  have rp := exchangeImageFork j Δ keep rightParse
  have p := exchangeImageFork j Δ keep bagged
  have a' := exchangeImageFork j Δ keep ml
  have b' := exchangeImageFork j Δ keep mr
  simp only [parserRename,sucRelabel] at lp rp
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at p
  simp only [exchangeImageUnaryRename] at a' b'
  obtain ⟨e₁⟩ := exact_OpenActualDenseArgsMeasure F B β Δ (a.relabel j) l (m.relabel j) (ys 0) lp a' dl
  obtain ⟨e₂⟩ := exact_OpenActualDenseArgsMeasure F B β Δ (b.relabel j) r (n.relabel j) (ys 1) rp b' dr
  obtain ⟨e⟩ := exact_OpenDenseArgumentFoldPermutation F B β Δ l r (ys 0) (ys 1) p dl dr
  rw [eqnRelabel]
  exact ⟨trans e₁ (trans e (symm e₂))⟩

theorem exact_OpenRawBagMeasureInvariant : OpenRawBagMeasureInvariant := by
  intro F B α Γ a b m n bagged ml mr
  apply exact_OpenRawExchangeBagCases B α Γ a b (eqn m n) bagged
  intro β j Δ l r keep lp rp perm
  have a' := exchangeImageFork j Δ keep ml
  have b' := exchangeImageFork j Δ keep mr
  simp only [exchangeImageUnaryRename] at a' b'
  rw [eqnRelabel]
  exact withParsers F (a.relabel j) (b.relabel j) l r (m.relabel j) (n.relabel j) lp rp perm a' b'

#print axioms exact_OpenRawBagMeasureInvariant

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureProofV1
