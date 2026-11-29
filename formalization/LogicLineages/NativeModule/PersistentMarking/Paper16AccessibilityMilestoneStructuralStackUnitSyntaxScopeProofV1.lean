module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof

/-! Bind the physical original syntax proof under raw-code induction.
Frozen target SHA-256 `c44a3767ff9e10e8877e911315c2d6c31dc57bba6fd807f16ac257de908d5d4d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z suc sucRelabel zRelabel bindEmbedding varBind sucSubst zSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

private theorem oneTapeSubst {β : Type} (raw : OTerm α) (tape : α → OTerm β) :
    (fun i : Fin 1 => ((![raw] : Fin 1 → OTerm α) i).subst tape) = ![raw.subst tape] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem rowSubst {β : Type} (S Va : Program 1) (raw : OTerm α) (tape : α → OTerm β) :
    (unitSyntaxRow S Va raw).subst (fun a => emb (tape a)) =
      unitSyntaxRow S Va (raw.subst tape) := by
  simp only [unitSyntaxRow,valid,impSubst,programSubst,oneTapeSubst,sucSubst,zSubst]

private theorem rowRename {β : Type} (S Va : Program 1) (raw : OTerm α) (j : α → β) :
    (unitSyntaxRow S Va raw).relabel j = unitSyntaxRow S Va (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (unitSyntaxRow S Va raw).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem unitSyntaxEarlierRename {β : Type} (S Va : Program 1) (raw : OTerm α) (j : α → β) :
    (unitSyntaxEarlier S Va raw).relabel j = unitSyntaxEarlier S Va (raw.relabel j) := by
  unfold unitSyntaxEarlier
  rw [belowRename]
  unfold unitSyntaxPredicate
  rw [rowRename]
  rfl

private theorem rawInstantiate (S Va : Program 1) (raw : OTerm α) :
    instantiate (unitSyntaxPredicate S Va) (emb raw) = unitSyntaxRow S Va raw := by
  rw [unitSyntaxPredicate,instantiate,bindEmbedding,rowSubst]
  simp only [varBind]

private theorem predicateLift (S Va : Program 1) :
    lift (unitSyntaxPredicate S Va (α := α)) = unitSyntaxPredicate S Va (α := α ⊕ Fin 1) := by
  unfold lift unitSyntaxPredicate
  rw [rowRename]
  rfl

theorem exact_UnitSyntaxAtEarlier (S Va : Program 1) (raw child : OTerm α)
    (early : D B Γ (ltF child raw)) (held : D B Γ (unitSyntaxEarlier S Va raw)) :
    D B Γ (unitSyntaxRow S Va child) := by
  obtain ⟨forever⟩ := held
  obtain ⟨less⟩ := early
  have use := Derivation.universalElimination (emb child) forever
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (unitSyntaxPredicate S Va)) (emb child)) at use
  rw [belowElimSyntax,rawInstantiate] at use
  exact ⟨Derivation.implicationElimination use less⟩

theorem exact_UnitSyntaxByInduction (step : UnitSyntaxStep) : UnitSyntaxFromStructural := by
  intro Ann TV HV B α Γ raw S V ok
  let Va := unitAuxSyntax V TV
  let motivate : Formula (α ⊕ Fin 1) := unitSyntaxPredicate S Va
  have localStep : D B (below (lift motivate) (.var (.inr 0)) :: Γ.map weaken) motivate := by
    change D B (below (lift (unitSyntaxPredicate S Va (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      ((valid S (.var (.inr 0))).imp (valid Va (.var (.inr 0))))
    rw [predicateLift]
    apply Nonempty.map Derivation.implicationIntroduction
    exact step Ann TV HV B (α ⊕ Fin 1) _ (.var (.inr 0))
      ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction motivate localStep
  have here := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (unitSyntaxPredicate S Va) (emb raw)) at here
  rw [rawInstantiate] at here
  exact ok.map (Derivation.implicationElimination here)

#print axioms exact_UnitSyntaxAtEarlier
#print axioms exact_UnitSyntaxByInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxScopeProofV1
