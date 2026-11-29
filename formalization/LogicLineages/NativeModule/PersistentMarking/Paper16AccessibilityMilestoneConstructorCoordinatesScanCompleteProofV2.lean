module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLeastNumberProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

/-! Internal arithmetic witness preservation and induction for the selected
bounded scanner. Target SHA-256 d7d373cb5b4f8c23a2229efd457c3a6eb96b60a55445cf96cb9e3fc792ebefac. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impInstantiate impSubst liftNext varNext)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLeastNumberProof (actualNothingBelowZero actualRightSuccessorSplit)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderInstantiate orderSubst)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction refl)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z eqn nextEmbedding bindEmbedding liftBind varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2
  (certificateRename goodScanSubst goodScanIntro exact_ScanAtCurrent exact_ScanPreservesGood)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (mp impI hyp wk exfalso)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retapeCertificate (d : Program 3) (s t w v : OTerm α)
    (held : Nonempty (Derivation body Γ (checkedCertificate d s t w)))
    (equal : Nonempty (Derivation body Γ (eqn w v))) :
    Nonempty (Derivation body Γ (checkedCertificate d s t v)) := by
  unfold checkedCertificate programGraph at held ⊢
  apply graphInputTransport body α 3 Γ _ (suc z) ![s,w,t] ![s,v,t] _ held
  intro i
  rw [onEquality]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) i
  · exact ⟨refl s⟩
  · exact equal
  · exact ⟨refl t⟩

private def motive (d : Program 3) (s t w : OTerm α) : Formula (α ⊕ Fin 1) :=
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  (ltF (w.relabel Sum.inl) n).imp (goodScan d n (s.relabel Sum.inl) (t.relabel Sum.inl))

private theorem motiveInstance (d : Program 3) (s t w n : OTerm α) :
    instantiate (motive d s t w) (emb n) = (ltF w n).imp (goodScan d n s t) := by
  rw [motive, impInstantiate, orderInstantiate]
  simp only [liftBind, varBind, instantiate, bindEmbedding, goodScanSubst]

private theorem motiveSuccessor (d : Program 3) (s t w : OTerm α) :
    successorInstance (motive d s t w) =
      (ltF (w.relabel Sum.inl) (suc (.var (.inr 0)))).imp
        (goodScan d (suc (.var (.inr 0))) (s.relabel Sum.inl) (t.relabel Sum.inl)) := by
  simp only [motive, successorInstance, nextEmbedding, impSubst, orderSubst, goodScanSubst,
    liftNext, varNext]

theorem exact_ScanCompleteBelowBound : ScanCompleteBelowBound := by
  intro d body α Γ fuel s t w cert below
  let θ := motive d s t w
  have start : Nonempty (Derivation body Γ (instantiate θ (emb z))) := by
    rw [motiveInstance]
    have impossible : Nonempty (Derivation body Γ ((ltF w z).not)) :=
      (actualNothingBelowZero body α w).map (fun d => weakenClosed d Γ)
    exact impI (exfalso (mp (wk impossible) hyp))
  have step : Nonempty (Derivation body (θ :: Γ.map weaken) (successorInstance θ)) := by
    rw [motiveSuccessor]
    apply impI
    let j : α → α ⊕ Fin 1 := Sum.inl
    let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
    let current := ltF (w.relabel j) (suc n)
    let Δ := current :: θ :: Γ.map weaken
    have known : Nonempty (Derivation body Δ current) := hyp
    have ih : Nonempty (Derivation body Δ θ) := wk hyp
    have certificate : Nonempty (Derivation body Δ
        (checkedCertificate d (s.relabel j) (t.relabel j) (w.relabel j))) := by
      have moved := renameInto cert j Δ
        (fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)))
      rwa [certificateRename] at moved
    have decision : Nonempty (Derivation body Δ
        (current.imp (ltF (w.relabel j) n ⊔ eqn (w.relabel j) n))) := by
      have h := actualRightSuccessorSplit body (α ⊕ Fin 1) (w.relabel j) n
      rw [onEquality] at h
      exact h.map (fun proof => weakenClosed proof Δ)
    apply stationaryCases (mp decision known)
    · have came : Nonempty (Derivation body (ltF (w.relabel j) n :: Δ)
          (goodScan d n (s.relabel j) (t.relabel j))) := mp (wk ih) hyp
      exact exact_ScanPreservesGood d body _ _ n (s.relabel j) (t.relabel j) came
    · have exactCert : Nonempty (Derivation body (eqn (w.relabel j) n :: Δ)
          (checkedCertificate d (s.relabel j) (t.relabel j) n)) :=
        retapeCertificate d (s.relabel j) (t.relabel j) (w.relabel j) n (wk certificate) hyp
      exact goodScanIntro d (suc n) (s.relabel j) (t.relabel j) n
        (exact_ScanAtCurrent d body _ _ n (s.relabel j) (t.relabel j) exactCert) exactCert
  obtain ⟨base⟩ := start
  obtain ⟨bump⟩ := step
  have instance' := Derivation.universalElimination (emb fuel) (natInduction θ base bump)
  rw [motiveInstance] at instance'
  exact mp ⟨instance'⟩ below

#print axioms exact_ScanCompleteBelowBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2
