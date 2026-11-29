module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundProofV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralMemoRoundApplicationSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOpenRoundsChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePackedLeast (poolAtSeed)
open NumberedWindowInternalSparseDirectedRounds (members membersTape poolLength)
open NumberedWindowInternalSparseOpenRoundsChecks (exact_OpenMembersAtLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalLiteralPackedLeastOnProof
open NumberedWindowInternalLiteralLeastOnAtPoolsProof (seedOn)
open NumberedWindowInternalLiteralLeastOnEdgeProof (exact_OpenLeastOnSeedReport)
open NumberedWindowInternalLiteralLeastOnMinimumProof (exact_OpenLeastOnSelected)

attribute [local irreducible] programGraph
variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem poolArgs (Cf : Program 3) (sf : Settings) (xs : Fin 3 → OTerm α) (vertices : OTerm α)
    (v : Nonempty (Derivation body Γ (unary (scratchVertices Cf sf) vertices (xs 2)))) (k : Fin 4) :
    Nonempty (Derivation body Γ (programGraph
      ((![poolAtSeed Cf sf,.projection 0,.projection 1,.projection 2] : Fin 4 → Program 3) k)
      (membersTape vertices (xs 0) (xs 1) (xs 2) k) xs)) := by
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => ?_) b) a) k
  · apply compositionValue (scratchVertices Cf sf) (fun _ : Fin 1 => .projection 2)
      vertices xs ![xs 2] v
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 2 xs
  · exact projectionValue 0 xs
  · exact projectionValue 1 xs
  · obtain rfl := Fin.eq_zero c
    exact projectionValue 2 xs


open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundProofV1 (exact_OpenRoundMotiveTransport)

/-! Frozen target0a2220adf54ceb3dcfdceaddfee423ba01699e43d04cdca0f05c59d5c40bb4a3.
The original selected-class receipt supplies actual round membership. -/

theorem exact_OpenClassMotiveTransport : OpenClassMotiveTransport := by
  intro C E s body α Γ ctx ty seed selected θ step initial least
  apply exact_OpenLeastOnSeedReport C E s ctx ty seed selected _ least
  intro β j Δ verts pool keep report
  rw [motiveAtRename]
  obtain ⟨rep⟩ := report
  let c := ctx.relabel j
  let t := ty.relabel j
  let f := seed.relabel j
  let pick := selected.relabel j
  let xs : Fin 3 → OTerm β := ![c,t,f]
  have pooled : Nonempty (Derivation body Δ (programGraph (membersAtSeedOn C E s) pool xs)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight rep)⟩
  have atV : Nonempty (Derivation body Δ (unary (scratchVertices C s) verts (xs 2))) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight rep)⟩
  have hit := exact_OpenLeastOnSelected C E s c t f pool pick
    ⟨Derivation.conjunctionLeft rep⟩ pooled
  have computed : Nonempty (Derivation body Δ (programGraph (members E) pool (membersTape verts c t f))) :=
    compositionRecover (members E) ![poolAtSeed C s,.projection 0,.projection 1,.projection 2]
      pool xs (membersTape verts c t f) pooled (poolArgs C s xs verts atV)
  have start := renameInto initial j Δ keep
  rw [motiveAtRename] at start
  have paid := classMotiveStepRename E ctx ty θ step j Δ keep
  apply programCases poolLength ![verts] _
  intro γ n Θ fuel stay bound
  rw [motiveAtRename]
  rw [unaryInputsRename] at bound
  have rr := renameInto computed n Θ stay
  simp only [programRename,membersTape,quadInputsRename] at rr
  have found := renameInto hit n Θ stay
  rw [graphRename] at found
  have seedMotive := renameInto start n Θ stay
  rw [motiveAtRename] at seedMotive
  have edgeMotive := classMotiveStepRename E c t (motiveRename θ j) paid n Θ stay
  obtain ⟨len⟩ := exact_OpenMembersAtLength E body γ Θ (pool.relabel n) fuel
    (verts.relabel n) (c.relabel n) (t.relabel n) (f.relabel n)
  obtain ⟨l⟩ := bound
  obtain ⟨r⟩ := rr
  have rounds := Derivation.implicationElimination (Derivation.conjunctionLeft
    (Derivation.implicationElimination len l)) r
  exact exact_OpenRoundMotiveTransport E body γ Θ fuel (verts.relabel n) (c.relabel n) (t.relabel n)
    (f.relabel n) (pool.relabel n) (pick.relabel n) (motiveRename (motiveRename θ j) n)
    edgeMotive seedMotive ⟨rounds⟩ found

#print axioms exact_OpenClassMotiveTransport
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveProofV1
