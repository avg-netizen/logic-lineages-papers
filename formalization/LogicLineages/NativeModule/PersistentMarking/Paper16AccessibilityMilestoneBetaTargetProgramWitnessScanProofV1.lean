module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScanWitnessChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedSeenOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedSeenOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseMinimumBoundWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRetainedScanEqualityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFilterInclusionMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique emptyRename)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consValue pairGraph)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight strictTrans)
open ID1Completion.InternalUnpairReverseBoundsProof (actualOriginalPairingCoordinateBounds)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalQuotientComparisonProof (orRight)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open SourceComputabilityFormulaSupportProof (existsOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedSeen (scan scanGraph acceptEdge)
open NumberedWindowInternalSparseDirectedSeenOpenChecks (exact_OpenDirectedSeenWitness)
open NumberedWindowInternalSparseDirectedSeenOpenSyntaxProof (witnessBinder)
open NumberedWindowInternalSparseScanWitnessChecks (exact_WitnessRowAcceptance)
open NumberedWindowInternalSparseMinimumBoundWitnessProof (irrefl)
open NumberedWindowInternalSparseFilterInclusionMemberConsProof (consInversion)
open NumberedWindowInternalSparseFilterInclusionSyntaxProof (missGraph)
open NumberedWindowInternalSparseRetainedScanEqualityProof (equalityOfHit)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def boundAt (pool candidate : OTerm α) : Formula α :=
  (memberGraph pool candidate).imp (ltF candidate pool)

private def boundMotive (candidate : OTerm α) : Formula (α ⊕ Fin 1) :=
  boundAt (.var (.inr 0)) (candidate.relabel Sum.inl)

private theorem boundAtCode (candidate pool : OTerm α) :
    atCode (boundMotive candidate) pool = boundAt pool candidate := by
  rw [atCode,instantiate,bindEmbedding]
  change (boundAt (.var (.inr 0)) (candidate.relabel Sum.inl)).subst _ = _
  simp only [boundAt,impSubst,memberSubst,orderSubst,liftBind,varBind]

private theorem boundAtIndex (candidate : OTerm α) (i : Fin 3) :
    atIndex (boundMotive candidate) i = boundAt (.var (.inr i)) (candidate.relabel Sum.inl) := by
  unfold atIndex
  let x : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let k : OTerm (α ⊕ Fin 1) := candidate.relabel Sum.inl
  change ((memberGraph x k).relabel _).imp ((ltF k x).relabel _) = _
  rw [NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof.graphRename,orderRename]
  simp only [x,k,Term.relabel_relabel,Term.relabel]
  rfl

private theorem consHeadDescent (pool h tail : OTerm α) (held : D B Γ (consGraph pool h tail)) :
    D B Γ (ltF h pool) := by
  apply programCases ID1Completion.InternalPairing.pairing (Fin.cons h (Fin.cons tail Fin.elim0)) _
  intro β j Δ p keep paired
  rw [orderRename]
  let n := pool.relabel j
  let a := h.relabel j
  let t := tail.relabel j
  simp only [consTermRename,emptyRename] at paired
  change D B Δ (pairGraph p a t) at paired
  have original := renameInto held j Δ keep
  rw [consGraphRename] at original
  obtain ⟨same⟩ := valueUnique consCode n (suc p) (Fin.cons a (Fin.cons t Fin.elim0))
    original (consValue p a t paired)
  obtain ⟨bounds⟩ := closedApply (actualOriginalPairingCoordinateBounds B β p a t) paired
  exact ⟨orderRight a (symm same) (Derivation.conjunctionLeft bounds)⟩

private theorem consBound (pool h tail candidate : OTerm α)
    (cell : D B Γ (consGraph pool h tail)) (prior : D B Γ (boundAt tail candidate)) :
    D B Γ (boundAt pool candidate) := by
  let A := memberGraph pool candidate
  let P := (missGraph h candidate).not
  let Q := memberGraph tail candidate
  let Δ := A :: Γ
  obtain ⟨own⟩ := cell
  obtain ⟨last⟩ := prior
  have hit : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  obtain ⟨split⟩ := consInversion pool h tail candidate ⟨addHyp own A⟩ ⟨hit⟩
  obtain ⟨same⟩ := equalityOfHit h candidate (body := B) (Γ := P :: Δ)
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨headBelow⟩ := consHeadDescent pool h tail ⟨addHyp (addHyp own A) P⟩
  have here : Derivation B (P :: Δ) (ltF candidate pool) := orderLeft pool same headBelow
  have below : Derivation B (Q :: Δ) (ltF candidate tail) :=
    Derivation.implicationElimination (addHyp (addHyp last A) Q) (Derivation.hypothesis List.mem_cons_self)
  obtain ⟨there⟩ := strictTrans candidate tail pool ⟨below⟩
    (consTailDescent pool h tail ⟨addHyp (addHyp own A) Q⟩)
  exact ⟨Derivation.implicationIntroduction (disjunctionElimination split
    (Derivation.implicationIntroduction here) (Derivation.implicationIntroduction there))⟩

private theorem boundConstructors (candidate : OTerm α) :
    D B Γ (constructors (boundMotive candidate)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (boundMotive candidate))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n h t
  let R := boundAt t (candidate.relabel j)
  let Δ := R :: C :: Γ.map (fun p => p.relabel j)
  change D B (Γ.map (fun p => p.relabel j))
    (C.imp ((atIndex (boundMotive candidate) 2).imp (atIndex (boundMotive candidate) 0)))
  simp only [boundAtIndex]
  obtain ⟨finish⟩ := consBound (Γ := Δ) n h t (candidate.relabel j)
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction finish)⟩

theorem exact_ScratchMemberRawBound : ScratchMemberRawBound := by
  intro B α Γ pool candidate
  have base : D B Γ (atCode (boundMotive candidate) z) := by
    rw [boundAtCode]
    obtain ⟨bad⟩ := exact_NoScratchNilMember (B := B) (Γ := memberGraph z candidate :: Γ)
      candidate ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact ⟨Derivation.implicationIntroduction (Derivation.explosion bad)⟩
  obtain ⟨start⟩ := base
  obtain ⟨step⟩ := boundConstructors (B := B) (Γ := Γ) candidate
  have h : D B Γ (premises (boundMotive candidate)) := ⟨Derivation.conjunctionIntroduction start step⟩
  have checked := actualOriginalListInductionAtCode B α Γ (boundMotive candidate) pool h
  rw [boundAtCode] at checked
  exact checked

private theorem scanProjections (pool fixedA fixedB : OTerm α) (i : Fin 4) :
    let paths : Fin 4 → Program 3 := ![.projection 0,.projection 1,.projection 2,.projection 0]
    D B Γ (programGraph (paths i) ((![pool,fixedA,fixedB,pool] : Fin 4 → OTerm α) i)
      ![pool,fixedA,fixedB]) :=
  Fin.cases (projectionValue 0 ![pool,fixedA,fixedB])
    (Fin.cases (projectionValue 1 ![pool,fixedA,fixedB])
      (Fin.cases (projectionValue 2 ![pool,fixedA,fixedB])
        (Fin.cases (projectionValue 0 ![pool,fixedA,fixedB]) (fun j => Fin.elim0 j)))) i

theorem exact_WitnessScanIntro : WitnessScanIntro := by
  intro Q B α Γ pool a b q present accepted
  obtain ⟨law⟩ := exact_WitnessRowAcceptance Q B α Γ pool a b q pool
  obtain ⟨occurs⟩ := present
  obtain ⟨yes⟩ := accepted
  have found : D B Γ (scanGraph Q pool a b pool) := ⟨Derivation.implicationElimination law
    (Derivation.conjunctionIntroduction occurs (orRight yes))⟩
  exact compositionValue (scan Q) ![.projection 0,.projection 1,.projection 2,.projection 0] (suc z)
    ![pool,a,b] ![pool,a,b,pool] found (scanProjections pool a b)

theorem exact_WitnessScanCases : WitnessScanCases := by
  intro Q B α Γ pool a b goal scanRun finish
  obtain ⟨law⟩ := exact_OpenDirectedSeenWitness Q B α Γ pool a b pool
  obtain ⟨found⟩ := compositionRecover (scan Q)
    ![.projection 0,.projection 1,.projection 2,.projection 0] (suc z)
    ![pool,a,b] ![pool,a,b,pool] scanRun (scanProjections pool a b)
  let X := α ⊕ Fin 1
  let j : α → X := Sum.inl
  let q : OTerm X := .var (.inr 0)
  let code := pool.relabel j
  let row := witnessBinder Q pool a b pool
  let Δ := row :: Γ.map weaken
  have witnessed : Derivation B Γ (existsOne row) := Derivation.implicationElimination law found
  have h : Derivation B Δ row := Derivation.hypothesis List.mem_cons_self
  let left := eqn q code
  let right := acceptEdge Q (a.relabel j) (b.relabel j) q code
  have split : Derivation B Δ (left ⊔ right) := Derivation.conjunctionRight h
  have present : Derivation B Δ (memberGraph code q) := Derivation.conjunctionLeft h
  obtain ⟨bound⟩ := exact_ScratchMemberRawBound B X (left :: Δ) code q
  have below := Derivation.implicationElimination bound (addHyp present left)
  have same : Derivation B (left :: Δ) (eqn q code) := Derivation.hypothesis List.mem_cons_self
  obtain ⟨impossible⟩ := irrefl (body := B) (Γ := left :: Δ) code
  have no : Derivation B (left :: Δ) (goal.relabel j) :=
    Derivation.explosion (Derivation.implicationElimination impossible (orderLeft code same below))
  have keep (p : Formula α) (used : p ∈ Γ) : p.relabel j ∈ right :: Δ :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,used,rfl⟩))
  obtain ⟨yes⟩ := finish X j (right :: Δ) q keep ⟨addHyp present right⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have out := disjunctionElimination split
    (Derivation.implicationIntroduction no) (Derivation.implicationIntroduction yes)
  exact ⟨Derivation.existentialElimination witnessed out⟩

#print axioms exact_ScratchMemberRawBound
#print axioms exact_WitnessScanIntro
#print axioms exact_WitnessScanCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanProofV1

