module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowCasesProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCompositionCases threeTuple)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary hopCodeTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationAddress applicationCheck)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowProofV2 (exact_WitnessCertificateValue)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fieldAt (p : Program 1) (k : Fin 4) (out : OTerm α)
    (xs : Fin 4 → OTerm α) (h : D B Γ (unary p out (xs k))) :
    D B Γ (programGraph (atWitnessSlot p k) out xs) := by
  apply compositionValue p ![.projection k] out xs ![xs k] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue k xs

private theorem recoverWitnessApp (p L : Program 3) (x u y q pool t : OTerm α)
    (held : D B Γ (programGraph (.composition (applicationCheck p L) unbundle) (suc z)
      ![rawCons x u,y,q,pool]))
    (address : D B Γ (programGraph (witnessApplication L) t ![rawCons x u,y,q,pool])) :
    D B Γ (programGraph p (suc z) ![x,u,t]) := by
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  let ys : Fin 3 → OTerm α := ![x,u,y]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) x u
  have head := fieldAt cellHead 0 x xs ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have tail := fieldAt cellTail 0 u xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have parts (i : Fin 3) : D B Γ (programGraph (unbundle i) (ys i) xs) :=
    Fin.cases head (Fin.cases tail (Fin.cases (projectionValue 1 xs) (fun i => Fin.elim0 i))) i
  have use := compositionRecover (applicationAddress L) unbundle t xs ys address parts
  have check := compositionRecover (applicationCheck p L) unbundle (suc z) xs ys held parts
  apply compositionRecover p ![.projection 0,.projection 1,applicationAddress L]
    (suc z) ys ![x,u,t] check
  intro i
  exact Fin.cases (projectionValue 0 ys)
    (Fin.cases (projectionValue 1 ys) (Fin.cases use (fun j => Fin.elim0 j))) i

private theorem retapeMiddleLast (P : Program 3) (out a b b' c c' : OTerm α)
    (mid : D B Γ (eqn b b')) (last : D B Γ (eqn c c'))
    (held : D B Γ (programGraph P out ![a,b,c])) :
    D B Γ (programGraph P out ![a,b',c']) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 3 Γ (OrdinaryArithmetic.graphFormula P)
    out ![a,b,c] ![a,b',c'] _ held
  intro i
  rw [onEquality]
  exact Fin.cases (show D B Γ (eqn a a) from ⟨refl a⟩)
    (Fin.cases mid (Fin.cases last (fun k => Fin.elim0 k))) i

private theorem retapeFirst (P : Program 3) (out a a' b c : OTerm α)
    (first : D B Γ (eqn a a')) (held : D B Γ (programGraph P out ![a,b,c])) :
    D B Γ (programGraph P out ![a',b,c]) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 3 Γ (OrdinaryArithmetic.graphFormula P)
    out ![a,b,c] ![a',b,c] _ held
  intro i
  rw [onEquality]
  exact Fin.cases first (Fin.cases (show D B Γ (eqn b b) from ⟨refl b⟩)
    (Fin.cases (show D B Γ (eqn c c) from ⟨refl c⟩) (fun k => Fin.elim0 k))) i

set_option maxHeartbeats 600000 in
theorem exact_WitnessCheckCases : WitnessCheckCases := by
  intro p h L U B α Γ x u y pool q goal accepted finish
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  let appCall : Program 4 := .composition (applicationCheck p L) unbundle
  let hopSlots : Fin 3 → Program 4 := ![witnessApplication L,witnessTape U,.projection 1]
  obtain ⟨checks⟩ := conjunctionRecover appCall (.composition h hopSlots) xs accepted
  have checkedApp : D B Γ (programGraph appCall (suc z) xs) := ⟨Derivation.conjunctionLeft checks⟩
  apply programCompositionCases h hopSlots (suc z) xs goal ⟨Derivation.conjunctionRight checks⟩
  intro β j ys Δ keep realHop parts
  let x' := x.relabel j
  let u' := u.relabel j
  let y' := y.relabel j
  let q' := q.relabel j
  let pool' := pool.relabel j
  let zs : Fin 4 → OTerm β := ![rawCons x' u',y',q',pool']
  have moved (i : Fin 3) : D B Δ (programGraph (hopSlots i) (ys i) zs) := by
    simpa only [xs,zs,x',u',y',q',pool',quadInputsRename,rawConsRename] using parts i
  have appAt : D B Δ (programGraph appCall (suc z) zs) := by
    simpa only [xs,zs,x',u',y',q',pool',programRename,quadInputsRename,rawConsRename,sucRelabel,zRelabel]
      using renameInto checkedApp j Δ keep
  have original := recoverWitnessApp p L x' u' y' q' pool' (ys 0) appAt (moved 0)
  have target := valueUnique (.projection 1) (ys 2) y' zs (moved 2) (projectionValue 1 zs)
  let certSlots : Fin 3 → Program 4 := ![.projection 2,witnessInstance U,atWitnessSlot rawLeast 1]
  apply programCompositionCases witnessCertificate certSlots (ys 1) zs (goal.relabel j) (moved 1)
  intro γ n vs Θ stay physical components
  let m := n ∘ j
  let after := vs 2
  let r := vs 1
  let assigned : Fin 4 → OTerm γ := fun i => (zs i).relabel n
  have qEq := valueUnique (.projection 2) (vs 0) (q'.relabel n) assigned
    (components 0) (projectionValue 2 assigned)
  have certInputs : (![vs 0,r,after] : Fin 3 → OTerm γ) = vs := threeTuple vs
  have parsedCert : D B Θ (programGraph witnessCertificate ((ys 1).relabel n) ![vs 0,r,after]) := by
    rw [certInputs]
    exact physical
  have beginAt : D B Θ (programGraph witnessCertificate ((ys 1).relabel n) ![q'.relabel n,r,after]) :=
    retapeFirst witnessCertificate ((ys 1).relabel n) (vs 0) (q'.relabel n) r after qEq parsedCert
  let literal := hopCodeTerm after (q'.relabel n) (rootWitnessTerm betaPayload) r
  have certEq := valueUnique witnessCertificate ((ys 1).relabel n) literal ![q'.relabel n,r,after]
    beginAt (exact_WitnessCertificateValue B γ Θ (q'.relabel n) r after)
  have atY := renameInto target n Θ stay
  rw [eqnRelabel] at atY
  have oldHop := renameInto realHop n Θ stay
  simp only [programRename,sucRelabel,zRelabel] at oldHop
  have hopInputs : (fun i => (ys i).relabel n) = ![(ys 0).relabel n,(ys 1).relabel n,(ys 2).relabel n] := by
    calc
      _ = (fun i => ((![ys 0,ys 1,ys 2] : Fin 3 → OTerm β) i).relabel n) :=
        congrArg (fun ts : Fin 3 → OTerm β => fun i => (ts i).relabel n) (threeTuple ys).symm
      _ = _ := tripleInputsRename (ys 0) (ys 1) (ys 2) n
  rw [hopInputs] at oldHop
  have hopAt : D B Θ (programGraph h (suc z) ![(ys 0).relabel n,literal,y'.relabel n]) :=
    retapeMiddleLast h (suc z) ((ys 0).relabel n) ((ys 1).relabel n) literal
      ((ys 2).relabel n) (y'.relabel n) certEq atY
      oldHop
  have appNow : D B Θ (programGraph p (suc z) ![x.relabel m,u.relabel m,(ys 0).relabel n]) := by
    simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,x',u',m,Term.relabel_relabel]
      using renameInto original n Θ stay
  have keepM (f : Formula α) (used : f ∈ Γ) : f.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f used)
  have done := finish γ m Θ ((ys 0).relabel n) after r keepM appNow
    (by simpa only [literal,q',y',m,Term.relabel_relabel] using hopAt)
  simpa only [m,formulaRelabelComposition] using done

#print axioms exact_WitnessCheckCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowCasesProofV2

