module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOpenRoundsChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Carry a physical open parameterized observation through the selected
least. Frozen target SHA-256
`ffd3d29992787e5f8b685b04c68689f1cef904584d4374d7c1c371cee37d8441`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipOpenChecks (exact_OpenScratchMinimumOccurs)
open NumberedWindowInternalSparsePackedLeast (contextOption)
open NumberedWindowInternalSparseOrderedMinimum (scratchMinimum)
open NumberedWindowInternalSparseDirectedRounds (members membersTape poolLength)
open NumberedWindowInternalSparseOpenRoundsChecks (exact_OpenMembersAtLength)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed source)
open NumberedWindowInternalSparseRoundObservationSyntaxProof (observedRename sourceRename)
open NumberedWindowInternalSparseRoundObservationChecks (exact_RoundObservation)
open NumberedWindowInternalLiteralPackedLeastOnProof
  (leastOnGraph minimumAtMembersOn membersAtSeedOn)
open NumberedWindowInternalLiteralLeastOnMembersProof (exact_OpenLeastOnActualMembers)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

private theorem throughLength (E : Program 4) (M : Program 5)
    (ctx ty dst result env seed chosen value vertices pool : OTerm α)
    (held : D B Γ (source E M ctx ty dst result env seed value))
    (member : D B Γ (memberGraph pool chosen))
    (loaded : D B Γ (programGraph (members E) pool (membersTape vertices ctx ty seed))) :
    D B Γ (observed M ctx dst result env chosen value) := by
  apply programCases poolLength ![vertices] _
  intro β j Δ fuel keep length
  rw [observedRename]
  rw [unaryInputsRename] at length
  have preserved := renameInto held j Δ keep
  rw [sourceRename] at preserved
  have seen := renameInto member j Δ keep
  rw [graphRename] at seen
  have ran := renameInto loaded j Δ keep
  simp only [programRename,membersTape,quadInputsRename] at ran
  obtain ⟨rows⟩ := exact_OpenMembersAtLength E B β Δ (pool.relabel j) fuel (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j)
  obtain ⟨len⟩ := length
  obtain ⟨records⟩ := ran
  obtain ⟨inside⟩ := seen
  obtain ⟨start⟩ := preserved
  have round := Derivation.implicationElimination
    (Derivation.conjunctionLeft (Derivation.implicationElimination rows len)) records
  obtain ⟨law⟩ := exact_RoundObservation E M B β Δ fuel (vertices.relabel j) (ctx.relabel j)
    (ty.relabel j) (seed.relabel j) (pool.relabel j) (chosen.relabel j) (value.relabel j)
    (dst.relabel j) (result.relabel j) (env.relabel j)
  exact ⟨Derivation.implicationElimination law
    (Derivation.conjunctionIntroduction start (Derivation.conjunctionIntroduction round inside))⟩

private theorem throughMembers (C : Program 3) (E : Program 4) (s : Settings) (M : Program 5)
    (ctx ty dst result env seed chosen value pool : OTerm α)
    (held : D B Γ (source E M ctx ty dst result env seed value))
    (member : D B Γ (memberGraph pool chosen))
    (loaded : D B Γ (programGraph (membersAtSeedOn C E s) pool ![ctx,ty,seed])) :
    D B Γ (observed M ctx dst result env chosen value) := by
  apply programCases (scratchVertices C s) ![seed] _
  intro β j Δ vertices keep computed
  rw [observedRename]
  rw [unaryInputsRename] at computed
  have preserved := renameInto held j Δ keep
  rw [sourceRename] at preserved
  have seen := renameInto member j Δ keep
  rw [graphRename] at seen
  have packed := renameInto loaded j Δ keep
  rw [programRename,tripleInputsRename] at packed
  have runs := exact_OpenLeastOnActualMembers C E s (ctx.relabel j) (ty.relabel j) (seed.relabel j)
    vertices (pool.relabel j) computed packed
  exact throughLength E M (ctx.relabel j) (ty.relabel j) (dst.relabel j) (result.relabel j) (env.relabel j)
    (seed.relabel j) (chosen.relabel j) (value.relabel j) vertices (pool.relabel j) preserved seen runs

theorem exact_PackedLeastObservationTransfer : PackedLeastObservationTransfer := by
  intro C E s M B α Γ ctx ty dst result env seed chosen value paid initial least
  obtain ⟨one⟩ := paid
  obtain ⟨two⟩ := initial
  let initial : D B Γ (source E M ctx ty dst result env seed value) :=
    ⟨Derivation.conjunctionIntroduction one two⟩
  apply optionGraphCases contextOption (![ctx,ty,seed] : Fin 3 → OTerm α) _
  · intro β j Δ keep missing
    rw [tripleInputsRename] at missing
    have h := renameInto least j Δ keep
    simp only [leastOnGraph,programRename,sucRelabel,tripleInputsRename] at h
    let xs : Fin 3 → OTerm β := ![ctx.relabel j,ty.relabel j,seed.relabel j]
    have rejected := zeroBranchElim contextOption (constantZero 3) (minimumAtMembersOn C E s)
      (suc (chosen.relabel j)) xs missing h
    obtain ⟨bad⟩ := valueUnique (constantZero 3) (suc (chosen.relabel j)) z xs rejected (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ payload keep parsed
    rw [observedRename]
    rw [tripleInputsRename] at parsed
    have h := renameInto least j Δ keep
    simp only [leastOnGraph,programRename,sucRelabel,tripleInputsRename] at h
    have ready := renameInto initial j Δ keep
    rw [sourceRename] at ready
    let xs : Fin 3 → OTerm β := ![ctx.relabel j,ty.relabel j,seed.relabel j]
    have chosen' := successorBranchElim contextOption (constantZero 3)
      (minimumAtMembersOn C E s) (suc (chosen.relabel j)) payload xs parsed h
    apply programCompositionCases scratchMinimum (fun _ : Fin 1 => membersAtSeedOn C E s)
      (suc (chosen.relabel j)) xs (observed M (ctx.relabel j) (dst.relabel j)
        (result.relabel j) (env.relabel j) (chosen.relabel j) (value.relabel j)) chosen'
    intro γ k ys omega stay minimum pooled
    rw [observedRename]
    rw [sucRelabel] at minimum
    have ready' := renameInto ready k omega stay
    rw [sourceRename] at ready'
    have actualPool := pooled 0
    change D B omega (programGraph (membersAtSeedOn C E s) (ys 0)
      (fun i => ((![ctx.relabel j,ty.relabel j,seed.relabel j] : Fin 3 → OTerm β) i).relabel k)) at actualPool
    rw [tripleInputsRename] at actualPool
    have tuple : (![ys 0] : Fin 1 → OTerm γ) = ys := by
      funext i
      obtain rfl := Fin.eq_zero i
      rfl
    obtain ⟨occurs⟩ := exact_OpenScratchMinimumOccurs B γ omega (ys 0) ((chosen.relabel j).relabel k)
    change Derivation B omega ((programGraph scratchMinimum (suc ((chosen.relabel j).relabel k))
      (![ys 0] : Fin 1 → OTerm γ)).imp (memberGraph (ys 0) ((chosen.relabel j).relabel k))) at occurs
    rw [tuple] at occurs
    obtain ⟨min⟩ := minimum
    exact throughMembers C E s M ((ctx.relabel j).relabel k) ((ty.relabel j).relabel k)
      ((dst.relabel j).relabel k) ((result.relabel j).relabel k) ((env.relabel j).relabel k)
      ((seed.relabel j).relabel k) ((chosen.relabel j).relabel k) ((value.relabel j).relabel k)
      (ys 0) ready' ⟨Derivation.implicationElimination occurs min⟩ actualPool

private theorem fiveRename {β : Type} (a b c d e : OTerm α) (j : α → β) :
    (fun i : Fin 5 => ((![a,b,c,d,e] : Fin 5 → OTerm α) i).relabel j) =
      ![a.relabel j,b.relabel j,c.relabel j,d.relabel j,e.relabel j] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun w => Fin.elim0 w))))) i

theorem exact_PackedCommonLeastObservation : PackedCommonLeastObservation := by
  intro C E s M B α Γ ctx ty dst result env seed other chosen value law origin first second
  have paid : D B Γ (closed E M ctx ty dst result env value) := by
    simpa using law α id Γ value (fun f hf => by simpa using hf)
  let initial := exact_PackedLeastObservationTransfer C E s M B α Γ ctx ty dst result env seed chosen value
    paid origin first
  apply programCases M ![other,ctx,dst,result,env] (observed M ctx dst result env other value)
  intro β j Δ out keep found
  rw [fiveRename] at found
  have wanted := renameInto initial j Δ keep
  rw [observedRename] at wanted
  have minimum := renameInto second j Δ keep
  simp only [leastOnGraph,programRename,tripleInputsRename,sucRelabel] at minimum
  let c := ctx.relabel j
  let t := ty.relabel j
  let target := dst.relabel j
  let tyOut := result.relabel j
  let vals := env.relabel j
  let k := chosen.relabel j
  have arrived := exact_PackedLeastObservationTransfer C E s M B β Δ c t target tyOut vals
    (other.relabel j) k out (law β j Δ out keep) found minimum
  have equality := valueUnique M out (value.relabel j) ![k,c,target,tyOut,vals] arrived wanted
  rw [observedRename]
  exact outputTransport M out (value.relabel j) ![other.relabel j,c,target,tyOut,vals] equality found

#print axioms exact_PackedLeastObservationTransfer
#print axioms exact_PackedCommonLeastObservation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationProofV1

