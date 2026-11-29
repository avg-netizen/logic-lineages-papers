module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundWindowMotiveProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundOriginChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRetainedScanChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedSeenOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Arbitrary formula-motive induction over the original physical rounds.
Frozen target0a2220adf54ceb3dcfdceaddfee423ba01699e43d04cdca0f05c59d5c40bb4a3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalClosedProgramsBindingProof (introduction)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn z suc sucRelabel zRelabel bindEmbedding liftBind varBind nextEmbedding nextTerm nextLift)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalBinderTransportProof (actualRelabelSubstitution)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseRoundOriginChecks (exact_ZeroRoundOrigin exact_SuccessorRoundOrigin)
open NumberedWindowInternalSparseRetainedScanChecks (exact_RetainedPredecessor)
open NumberedWindowInternalSparseDirectedSeen (seenWitness witnessRow acceptEdge)
open NumberedWindowInternalSparseDirectedSeenOpenSyntaxProof (witnessBinder witnessUnfold)
open NumberedWindowInternalSparseDirectedRounds (rounds roundsTape)
open NumberedWindowInternalSparseOpenRoundsTargets (roundGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseRoundWindowMotiveProof (roundRename)
open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem zeroCore (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (vertices ctx ty seed out chosen : OTerm α)
    (start : D B Γ (motiveAt θ seed))
    (round : D B Γ (roundGraph E out z vertices ctx ty seed))
    (member : D B Γ (memberGraph out chosen)) : D B Γ (motiveAt θ chosen) := by
  obtain ⟨rule⟩ := exact_ZeroRoundOrigin exact_RetainedPredecessor E B α Γ out vertices ctx ty seed chosen
  have step := Derivation.implicationElimination rule (Classical.choice round)
  have found := Derivation.implicationElimination (Derivation.conjunctionLeft step) (Classical.choice member)
  exact motiveAtEqual θ seed chosen ⟨Derivation.conjunctionRight found⟩ start

private theorem fromWitness (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed before chosen : OTerm α)
    (paid : ClassMotiveStep E B Γ ctx ty θ)
    (old : D B Γ (fuelAt E θ fuel vertices ctx ty seed))
    (prior : D B Γ (roundGraph E before fuel vertices ctx ty seed))
    (witness : Derivation B Γ (seenWitness E before ctx ty chosen)) : D B Γ (motiveAt θ chosen) := by
  rw [witnessUnfold] at witness
  let j : α → α ⊕ Fin 1 := Sum.inl
  let w : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let Δ := witnessBinder E before ctx ty chosen :: Γ.map weaken
  have keep (φ : Formula α) (h : φ ∈ Γ) : φ.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩)
  have old' := renameInto old j Δ keep
  rw [fuelAtRename] at old'
  have round' := renameInto prior j Δ keep
  rw [roundRename] at round'
  have row : Derivation B Δ (witnessRow E (before.relabel j) (ctx.relabel j) (ty.relabel j) w (chosen.relabel j)) :=
    .hypothesis List.mem_cons_self
  obtain ⟨atW⟩ := fuelApply E (motiveRename θ j) (fuel.relabel j) (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j) (before.relabel j) w old' round'
    ⟨Derivation.conjunctionLeft row⟩
  let eq := eqn w (chosen.relabel j)
  let edge := acceptEdge E (ctx.relabel j) (ty.relabel j) w (chosen.relabel j)
  obtain ⟨left⟩ := motiveAtEqual (Γ := eq :: Δ) (motiveRename θ j) w (chosen.relabel j)
    ⟨Derivation.hypothesis List.mem_cons_self⟩ ⟨addHyp atW eq⟩
  obtain ⟨right⟩ := paid (α ⊕ Fin 1) j (edge :: Δ) w (chosen.relabel j)
    (fun φ h => List.mem_cons_of_mem _ (keep φ h))
    ⟨Derivation.hypothesis List.mem_cons_self⟩ ⟨addHyp atW edge⟩
  have result := disjunctionElimination (Derivation.conjunctionRight row)
    (Derivation.implicationIntroduction left) (Derivation.implicationIntroduction right)
  have final : Derivation B Δ (weaken (motiveAt θ chosen)) := by
    change Derivation B Δ ((motiveAt θ chosen).relabel j)
    rw [motiveAtRename]
    exact result
  exact ⟨Derivation.existentialElimination witness final⟩

private theorem stepCore (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed out chosen : OTerm α)
    (paid : ClassMotiveStep E B Γ ctx ty θ)
    (old : D B Γ (fuelAt E θ fuel vertices ctx ty seed))
    (round : D B Γ (roundGraph E out (suc fuel) vertices ctx ty seed))
    (member : D B Γ (memberGraph out chosen)) : D B Γ (motiveAt θ chosen) := by
  apply programCases (rounds E) (roundsTape fuel vertices ctx ty seed) _
  intro β j Δ before keep prior
  rw [motiveAtRename]
  have previous := renameInto old j Δ keep
  rw [fuelAtRename] at previous
  have run := renameInto round j Δ keep
  rw [roundRename,sucRelabel] at run
  have found := renameInto member j Δ keep
  rw [graphRename] at found
  have tape : (fun k => (roundsTape fuel vertices ctx ty seed k).relabel j) =
      roundsTape (fuel.relabel j) (vertices.relabel j) (ctx.relabel j) (ty.relabel j) (seed.relabel j) := by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))) i
  rw [tape] at prior
  obtain ⟨origin⟩ := exact_SuccessorRoundOrigin exact_RetainedPredecessor E B β Δ before
    (out.relabel j) (fuel.relabel j) (vertices.relabel j) (ctx.relabel j) (ty.relabel j)
    (seed.relabel j) (chosen.relabel j)
  have both := Derivation.conjunctionIntroduction (Classical.choice prior) (Classical.choice run)
  have oldAndNew := Derivation.implicationElimination origin both
  have observed := Derivation.implicationElimination (Derivation.conjunctionLeft oldAndNew) (Classical.choice found)
  exact fromWitness E (motiveRename θ j) (fuel.relabel j) (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j) before (chosen.relabel j)
    (classMotiveStepRename E ctx ty θ paid j Δ keep) previous prior (Derivation.conjunctionRight observed)

private theorem zeroFuelAt (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (vertices ctx ty seed : OTerm α) (start : D B Γ (motiveAt θ seed)) :
    D B Γ (fuelAt E θ z vertices ctx ty seed) := by
  apply introduction B α 2 Γ (fuelMatrix E θ z vertices ctx ty seed)
  let j : α → α ⊕ Fin 2 := Sum.inl
  let out : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let chosen : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let premise := roundGraph E out z (vertices.relabel j) (ctx.relabel j) (ty.relabel j) (seed.relabel j) ⊓ memberGraph out chosen
  let Δ := premise :: Γ.map (fun φ => φ.relabel j)
  have keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ :=
    fun φ h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩)
  have initial := renameInto start j Δ keep
  rw [motiveAtRename] at initial
  have src : Derivation B Δ premise := .hypothesis List.mem_cons_self
  obtain ⟨result⟩ := zeroCore E (motiveRename θ j) (vertices.relabel j) (ctx.relabel j)
    (ty.relabel j) (seed.relabel j) out chosen initial
    ⟨Derivation.conjunctionLeft src⟩ ⟨Derivation.conjunctionRight src⟩
  simpa only [fuelMatrix,fuelRow,zRelabel] using Nonempty.intro (Derivation.implicationIntroduction result)

private theorem succFuelAt (E : Program 4) (θ : Formula (α ⊕ Fin 1))
    (fuel vertices ctx ty seed : OTerm α) (paid : ClassMotiveStep E B Γ ctx ty θ)
    (old : D B Γ (fuelAt E θ fuel vertices ctx ty seed)) :
    D B Γ (fuelAt E θ (suc fuel) vertices ctx ty seed) := by
  apply introduction B α 2 Γ (fuelMatrix E θ (suc fuel) vertices ctx ty seed)
  let j : α → α ⊕ Fin 2 := Sum.inl
  let out : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let chosen : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let premise := roundGraph E out (suc (fuel.relabel j)) (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j) ⊓ memberGraph out chosen
  let Δ := premise :: Γ.map (fun φ => φ.relabel j)
  have keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ :=
    fun φ h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩)
  have previous := renameInto old j Δ keep
  rw [fuelAtRename] at previous
  have src : Derivation B Δ premise := .hypothesis List.mem_cons_self
  obtain ⟨result⟩ := stepCore E (motiveRename θ j) (fuel.relabel j) (vertices.relabel j)
    (ctx.relabel j) (ty.relabel j) (seed.relabel j) out chosen
    (classMotiveStepRename E ctx ty θ paid j Δ keep) previous
    ⟨Derivation.conjunctionLeft src⟩ ⟨Derivation.conjunctionRight src⟩
  simpa only [fuelMatrix,fuelRow,sucRelabel] using Nonempty.intro (Derivation.implicationIntroduction result)

private theorem motiveRenameNext (θ : Formula (α ⊕ Fin 1)) :
    motiveSubst (motiveRename θ (Sum.inl : α → α ⊕ Fin 1)) nextTerm =
      motiveRename θ (Sum.inl : α → α ⊕ Fin 1) := by
  unfold motiveSubst motiveRename
  rw [actualRelabelSubstitution,formulaRelabelAsSubst]
  congr 1
  funext a
  cases a <;> rfl

theorem exact_OpenRoundMotiveTransport : OpenRoundMotiveTransport := by
  intro E B α Γ fuel vertices ctx ty seed out chosen θ paid initial round member
  let j : α → α ⊕ Fin 1 := Sum.inl
  let k : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let phi : Formula (α ⊕ Fin 1) := fuelAt E (motiveRename θ j) k
    (vertices.relabel j) (ctx.relabel j) (ty.relabel j) (seed.relabel j)
  have hz : D B Γ (instantiate phi (emb z)) := by
    simpa only [phi,j,k,instantiate,bindEmbedding,fuelAtSubst,motiveRenameBind,liftBind,varBind]
      using zeroFuelAt E θ vertices ctx ty seed initial
  have hs : D B (phi :: Γ.map weaken) (successorInstance phi) := by
    have keep : ∀ φ ∈ Γ, φ.relabel j ∈ phi :: Γ.map weaken :=
      fun φ h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩)
    have step := succFuelAt (Γ := phi :: Γ.map weaken) E (motiveRename θ j) k
      (vertices.relabel j) (ctx.relabel j) (ty.relabel j) (seed.relabel j)
      (classMotiveStepRename E ctx ty θ paid j _ keep) ⟨Derivation.hypothesis List.mem_cons_self⟩
    dsimp only [phi]
    rw [successorInstance,nextEmbedding,fuelAtSubst,motiveRenameNext]
    simp only [nextLift]
    simpa only [k,nextTerm,Term.subst,Sum.elim_inr] using step
  have all := natInduction phi (Classical.choice hz) (Classical.choice hs)
  have atFuel := Derivation.universalElimination (emb fuel) all
  have here : D B Γ (fuelAt E θ fuel vertices ctx ty seed) := by
    simpa only [phi,j,k,instantiate,bindEmbedding,fuelAtSubst,motiveRenameBind,liftBind,varBind] using Nonempty.intro atFuel
  exact fuelApply E θ fuel vertices ctx ty seed out chosen here round member

#print axioms exact_OpenRoundMotiveTransport
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveRoundProofV1
