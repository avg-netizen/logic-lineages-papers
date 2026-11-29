module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalControlGraphSupportProof (compositionValue valueUnique outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode rankDispatch rankQuery)
open Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

private theorem query {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (code : Nat) (x f result : OTerm α)
    (read : D B Γ (unary headCode f x))
    (compared : D B Γ (programGraph equalityTest result ![f,numeral code])) :
    D B Γ (unary (rankQuery code) result x) := by
  apply compositionValue equalityTest ![headCode,literal 1 code] result ![x] ![f,numeral code] compared
  intro i
  exact Fin.cases read (Fin.cases (literalGraph code ![x]) (fun k => Fin.elim0 k)) i

private theorem literalMove {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (n : Nat) (x y out : OTerm α) (seen : D B Γ (unary (literal 1 n) out x)) :
    D B Γ (unary (literal 1 n) out y) := by
  have eq := valueUnique (literal 1 n) (numeral n) out ![x] (literalGraph n ![x]) seen
  exact outputTransport (literal 1 n) (numeral n) out ![y] eq (literalGraph n ![y])

theorem exact_RankDispatchSameHead : RankDispatchSameHead := by
  intro rows
  induction rows with
  | nil =>
    intro B α Γ x y f out hx hy found
    exact literalMove 0 x y out found
  | cons row tail ih =>
    obtain ⟨code,rank⟩ := row
    intro B α Γ x y f out hx hy found
    let check := rankQuery code
    let accept := literal 1 rank
    let next := rankDispatch tail
    let goal := unary (branch check next accept) out y
    change D B Γ goal
    have past : D B Γ (unary (branch check next accept) out x) := found
    apply optionGraphCases equalityTest ![f,numeral code] goal
    · intro β j Δ keep compared
      let a := x.relabel j
      let b := y.relabel j
      let h := f.relabel j
      let v := out.relabel j
      have yes : D B Δ (programGraph equalityTest z ![h,numeral code]) := by
        simpa only [binaryInputsRename,numeralRename,h] using compared
      have left : D B Δ (unary headCode h a) := by
        simpa only [unaryRename,h,a] using renameInto hx j Δ keep
      have right : D B Δ (unary headCode h b) := by
        simpa only [unaryRename,h,b] using renameInto hy j Δ keep
      have old : D B Δ (unary (branch check next accept) v a) := by
        simpa only [unaryRename,v,a] using renameInto past j Δ keep
      have previous := zeroBranchElim check next accept v ![a] (query code a h z left yes) old
      have held := ih B β Δ a b h v left right previous
      simp only [goal,unaryRename]
      exact zeroBranchIntro check next accept v ![b] (query code b h z right yes) held
    · intro β j Δ marker keep compared
      let a := x.relabel j
      let b := y.relabel j
      let h := f.relabel j
      let v := out.relabel j
      have yes : D B Δ (programGraph equalityTest (suc marker) ![h,numeral code]) := by
        simpa only [binaryInputsRename,numeralRename,h] using compared
      have left : D B Δ (unary headCode h a) := by
        simpa only [unaryRename,h,a] using renameInto hx j Δ keep
      have right : D B Δ (unary headCode h b) := by
        simpa only [unaryRename,h,b] using renameInto hy j Δ keep
      have old : D B Δ (unary (branch check next accept) v a) := by
        simpa only [unaryRename,v,a] using renameInto past j Δ keep
      have earlier := successorBranchElim check next accept v marker ![a] (query code a h (suc marker) left yes) old
      simp only [goal,unaryRename]
      exact successorBranchIntro check next accept v marker ![b] (query code b h (suc marker) right yes)
        (literalMove rank a b v earlier)

#print axioms exact_RankDispatchSameHead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadProofV1
