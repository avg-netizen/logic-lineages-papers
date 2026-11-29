module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue compositionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1 (witnessScan)
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanProofV1 (exact_WitnessScanIntro exact_WitnessScanCases)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem searchCoordinates (C : Program 3) (s : Settings)
    (x u y pool : OTerm α) (held : D B Γ (programGraph (applicationPool C s) pool ![x,u,y]))
    (i : Fin 3) :
    let ps : Fin 3 → Program 3 := ![applicationPool C s,consOf (.projection 0) (.projection 1),.projection 2]
    D B Γ (programGraph (ps i) ((![pool,rawCons x u,y] : Fin 3 → OTerm α) i) ![x,u,y]) := by
  let xs : Fin 3 → OTerm α := ![x,u,y]
  have together : D B Γ (programGraph (consOf (.projection 0) (.projection 1)) (rawCons x u) xs) := by
    unfold consOf
    apply compositionValue fieldCons (Fin.cons (.projection 0) (Fin.cons (.projection 1) Fin.elim0))
      (rawCons x u) xs ![x,u] (consGraph x u)
    intro k
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun a => Fin.elim0 a)) k
  exact Fin.cases held (Fin.cases together (Fin.cases (projectionValue 2 xs) (fun a => Fin.elim0 a))) i

theorem exact_BetaSearchIntro : BetaSearchIntro := by
  intro p h L C s U B α Γ x u y pool q cover found checked
  let row := witnessCheck p h L U
  have run := exact_WitnessScanIntro row B α Γ pool (rawCons x u) y q found checked
  exact compositionValue (witnessScan row)
    ![applicationPool C s,consOf (.projection 0) (.projection 1),.projection 2] (suc z)
    ![x,u,y] ![pool,rawCons x u,y] run (searchCoordinates C s x u y pool cover)

theorem exact_BetaSearchCases : BetaSearchCases := by
  intro p h L C s U B α Γ x u y goal checked finish
  let row := witnessCheck p h L U
  apply programCases (applicationPool C s) ![x,u,y] goal
  intro β j Δ pool keep actual
  rw [tripleInputsRename] at actual
  let x' := x.relabel j
  let u' := u.relabel j
  let y' := y.relabel j
  have accepted := renameInto checked j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at accepted
  have scan := compositionRecover (witnessScan row)
    ![applicationPool C s,consOf (.projection 0) (.projection 1),.projection 2] (suc z)
    ![x',u',y'] ![pool,rawCons x' u',y'] accepted (searchCoordinates C s x' u' y' pool actual)
  apply exact_WitnessScanCases row B β Δ pool (rawCons x' u') y' (goal.relabel j) scan
  intro γ n Θ q stay found test
  let m := n ∘ j
  have keepM (f : Formula α) (used : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f used)
  have past := renameInto actual n Θ stay
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at past
  rw [rawConsRename] at test
  have out := finish γ m Θ (pool.relabel n) q keepM past found
    (by simpa only [x',u',y',m,Term.relabel_relabel] using test)
  simpa only [m,formulaRelabelComposition] using out

#print axioms exact_BetaSearchIntro
#print axioms exact_BetaSearchCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedProofV1

