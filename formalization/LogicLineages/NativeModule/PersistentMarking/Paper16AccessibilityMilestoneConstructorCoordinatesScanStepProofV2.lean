module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof

/-! Original bounded-scan successor laws.
Frozen target SHA-256 d7d373cb5b4f8c23a2229efd457c3a6eb96b60a55445cf96cb9e3fc792ebefac. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue programRename)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst existsEmbeddedSubst liftTermSubst)
open ID1Completion.InternalDerivationRenamingSyntaxProof (existsRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z sucRelabel zRelabel sucSubst zSubst
  liftBind varBind bindEmbedding)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (scanWitness)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andI andL andR hyp wk impI mp ternaryVecSubst)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph

section Calculus

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem certificateRename {β : Type} (d : Program 3) (s t w : OTerm α) (j : α → β) :
    (checkedCertificate d s t w).relabel j =
      checkedCertificate d (s.relabel j) (t.relabel j) (w.relabel j) := by
  simp only [checkedCertificate, programRename, sucRelabel, zRelabel, tripleInputsRename]

theorem scanGraphRename {β : Type} (d : Program 3) (n s t out : OTerm α) (j : α → β) :
    (scanGraph d n s t out).relabel j =
      scanGraph d (n.relabel j) (s.relabel j) (t.relabel j) (out.relabel j) := by
  simp only [scanGraph, programRename, tripleInputsRename]

theorem scanRowSubst {β : Type} (d : Program 3) (n s t w : OTerm α) (ts : α → OTerm β) :
    (goodScanRow d n s t w).subst (fun a => emb (ts a)) =
      goodScanRow d (n.subst ts) (s.subst ts) (t.subst ts) (w.subst ts) := by
  simp only [goodScanRow, scanGraph, checkedCertificate, conjunctionSubst, programSubst,
    ternaryVecSubst, sucSubst, zSubst]

theorem goodScanSubst {β : Type} (d : Program 3) (n s t : OTerm α) (ts : α → OTerm β) :
    (goodScan d n s t).subst (fun a => emb (ts a)) =
      goodScan d (n.subst ts) (s.subst ts) (t.subst ts) := by
  simp only [goodScan, goodScanBinder, existsEmbeddedSubst,
    scanRowSubst, liftTermSubst] <;> rfl

theorem goodScanRename {β : Type} (d : Program 3) (n s t : OTerm α) (j : α → β) :
    (goodScan d n s t).relabel j =
      goodScan d (n.relabel j) (s.relabel j) (t.relabel j) := by
  rw [ID1Completion.InternalSourceIntroductionSyntaxProof.formulaRelabelAsSubst]
  change (goodScan d n s t).subst (fun a => emb (.var (j a))) =
    goodScan d (n.relabel j) (s.relabel j) (t.relabel j)
  rw [goodScanSubst]
  simp only [← ID1Completion.InternalSourceIntroductionSyntaxProof.termRelabelAsSubst]

theorem goodScanIntro (d : Program 3) (n s t w : OTerm α)
    (held : Nonempty (Derivation body Γ (scanGraph d n s t (suc w))))
    (cert : Nonempty (Derivation body Γ (checkedCertificate d s t w))) :
    Nonempty (Derivation body Γ (goodScan d n s t)) := by
  obtain ⟨row⟩ := andI held cert
  apply Nonempty.intro
  apply Derivation.existentialIntroduction (emb w)
  simp only [goodScanBinder, instantiate, bindEmbedding, scanRowSubst, liftBind, varBind]
  exact row

end Calculus

open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)

private abbrev test (direct : Program 3) : Program 4 := .composition direct ![.projection 2,.projection 0,.projection 3]
private abbrev chosen : Program 4 := .composition .succ (fun _ : Fin 1 => .projection 0)
private abbrev scanStep (direct : Program 3) : Program 4 :=
  branch (normalize (test direct)) (.projection 1) chosen

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem testInputs (n old s t : OTerm α) :
    ∀ i : Fin 3, Nonempty (Derivation body Γ
      (programGraph ((![.projection 2,.projection 0,.projection 3] : Fin 3 → Program 4) i)
        ((![s,n,t] : Fin 3 → OTerm α) i) ![n,old,s,t])) := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) i
  · exact projectionValue 2 ![n,old,s,t]
  · exact projectionValue 0 ![n,old,s,t]
  · exact projectionValue 3 ![n,old,s,t]

private theorem stepOn (d : Program 3) (n old s t : OTerm α)
    (held : Nonempty (Derivation body Γ (checkedCertificate d s t n))) :
    Nonempty (Derivation body Γ (programGraph (scanStep d) (suc n) ![n,old,s,t])) := by
  let xs : Fin 4 → OTerm α := ![n,old,s,t]
  have accept : Nonempty (Derivation body Γ (programGraph (test d) (suc z) xs)) :=
    compositionValue d ![.projection 2,.projection 0,.projection 3] (suc z) xs ![s,n,t]
      held (testInputs n old s t)
  have value : Nonempty (Derivation body Γ (programGraph chosen (suc n) xs)) := by
    apply compositionValue .succ (fun _ : Fin 1 => .projection 0) (suc n) xs ![n] (successorValue ![n])
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  exact successorBranchIntro (normalize (test d)) (.projection 1) chosen (suc n) z xs
    (normalizeAccept (test d) xs accept) value

private theorem stepOff (d : Program 3) (n old s t : OTerm α)
    (denied : Nonempty (Derivation body Γ (checkedCertificate d s t n).not)) :
    Nonempty (Derivation body Γ (programGraph (scanStep d) old ![n,old,s,t])) := by
  let xs : Fin 4 → OTerm α := ![n,old,s,t]
  let p := programGraph (test d) (suc z) xs
  have no : Nonempty (Derivation body Γ p.not) := by
    apply impI
    apply mp (wk denied)
    exact compositionRecover d ![.projection 2,.projection 0,.projection 3] (suc z) xs ![s,n,t]
      hyp (testInputs n old s t)
  exact zeroBranchIntro (normalize (test d)) (.projection 1) chosen old xs
    (normalizeReject (test d) xs no) (projectionValue 1 xs)

private theorem nextGraph (d : Program 3) (n s t old out : OTerm α)
    (prior : Nonempty (Derivation body Γ (scanGraph d n s t old)))
    (next : Nonempty (Derivation body Γ (programGraph (scanStep d) out ![n,old,s,t]))) :
    Nonempty (Derivation body Γ (scanGraph d (suc n) s t out)) := by
  unfold scanGraph scanWitness programGraph at prior ⊢
  unfold programGraph at next
  exact recursionSuccessorIntroduction Γ
    (OrdinaryArithmetic.graphFormula (constantZero 2)) (OrdinaryArithmetic.graphFormula (scanStep d))
    out n old ![s,t] prior next

theorem exact_ScanAtCurrent : ScanAtCurrent := by
  intro direct body α Γ fuel s t held
  apply programCases (scanWitness direct) ![fuel,s,t] (scanGraph direct (suc fuel) s t (suc fuel))
  intro β j Δ previous keep read
  rw [tripleInputsRename] at read
  rw [scanGraphRename, sucRelabel]
  have cert := renameInto held j Δ keep
  rw [certificateRename] at cert
  exact nextGraph direct (fuel.relabel j) (s.relabel j) (t.relabel j) previous (suc (fuel.relabel j))
    read (stepOn direct (fuel.relabel j) previous (s.relabel j) (t.relabel j) cert)

theorem exact_ScanPreservesGood : ScanPreservesGood := by
  intro d body α Γ n s t held
  let c := checkedCertificate d s t n
  apply byCases c
  · have cert : Nonempty (Derivation body (c :: Γ) c) := hyp
    exact goodScanIntro d (suc n) s t n (exact_ScanAtCurrent d body α _ n s t cert) cert
  · obtain ⟨prior⟩ := (wk (g := c.not) held)
    let J : α → α ⊕ Fin 1 := Sum.inl
    let last : OTerm (α ⊕ Fin 1) := .var (.inr 0)
    let formula := goodScanBinder d n s t
    let Δ := formula :: (c.not :: Γ).map weaken
    have stop : Nonempty (Derivation body Δ (checkedCertificate d (s.relabel J)
        (t.relabel J) (n.relabel J)).not) := by
      have old : Nonempty (Derivation body (c.not :: Γ) c.not) := hyp
      have moved := renameInto old J Δ
        (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
      change Nonempty (Derivation body Δ (c.relabel J).not) at moved
      simpa only [c, certificateRename] using moved
    have row : Nonempty (Derivation body Δ (goodScanRow d (n.relabel J)
        (s.relabel J) (t.relabel J) last)) := hyp
    have current := nextGraph d (n.relabel J) (s.relabel J) (t.relabel J) (suc last) (suc last) (andL row)
      (stepOff d (n.relabel J) (suc last) (s.relabel J) (t.relabel J) stop)
    have after := goodScanIntro d (suc (n.relabel J)) (s.relabel J) (t.relabel J) last current (andR row)
    have after' : Nonempty (Derivation body Δ ((goodScan d (suc n) s t).relabel J)) := by
      rw [goodScanRename, sucRelabel]
      exact after
    obtain ⟨after'⟩ := after'
    exact ⟨Derivation.existentialElimination prior after'⟩

#print axioms certificateRename
#print axioms scanGraphRename
#print axioms scanRowSubst
#print axioms goodScanSubst
#print axioms goodScanRename
#print axioms goodScanIntro
#print axioms exact_ScanAtCurrent
#print axioms exact_ScanPreservesGood

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2
