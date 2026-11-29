module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.ConditionalUpperUniformInstanceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Support for `Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1` (Fable G,
28 November 2026). No frozen target is proved here.

* `transportFamily` — Leibniz transport of a formula family along a derived equation, from the
  family's substitution law (`Derivation.equalityElimination`); instances for the five formulas of
  `SourceFacts`, for computability and for atoms.
* `smallerSubst`, `smallerRename` — the substitution law of the induction hypothesis of (L).
* `renameReports`, `renameFacts`, `transportFacts` — the report bundles move along a renaming and
  along a derived equation. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (eqn emb suc z bindEmbedding varBind eqnRelabel sucRelabel zRelabel sucSubst zSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourcePresentation (Data)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ConditionalUpperUniformInstanceProof (carrierSubst)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typedAt)
open ID1Completion.InternalAccessibilityRules (carrier)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
  (relabelOfSubst layerSubstOf argumentsSubst argumentsRename)
open Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (binaryVecSubst carrierRename typedRename computableRename atomSubst typedSubst computableSubst atomRename')
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

section Calculus

variable {body : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

/-- A derivation moves along a renaming, with the renamed formula given by an equation. -/
theorem moved {f : Formula α} {f' : Formula β} (h : Nonempty (Derivation body Γ f))
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (e : f.relabel j = f') : Nonempty (Derivation body Δ f') := by
  subst e
  exact renameInto h j Δ keep

theorem symmetric {s t : OTerm α} (h : Nonempty (Derivation body Γ (eqn s t))) :
    Nonempty (Derivation body Γ (eqn t s)) := by
  obtain ⟨d⟩ := h
  exact ⟨symm d⟩

/-- Leibniz transport of a formula family with a substitution law. -/
theorem transportFamily (F : (γ : Type) → OTerm γ → Formula γ)
    (law : ∀ (γ δ : Type) (v : OTerm γ) (ts : γ → OTerm δ),
      (F γ v).subst (fun a => emb (ts a)) = F δ (v.subst ts))
    (x y : OTerm α) (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (F α x))) : Nonempty (Derivation body Γ (F α y)) := by
  let row := F (α ⊕ Fin 1) (.var (.inr (0 : Fin 1)))
  have value (v : OTerm α) : instantiate row (emb v) = F α v := by
    simp only [instantiate, row, bindEmbedding, law, varBind]
  obtain ⟨same⟩ := same
  obtain ⟨held⟩ := held
  have old : Derivation body Γ (instantiate row (emb x)) := by rw [value]; exact held
  have shifted := Derivation.equalityElimination row (emb x) (emb y) same old
  rw [value] at shifted
  exact ⟨shifted⟩

theorem transportCarrier (data : Data) (c : Nat) (x y : OTerm α)
    (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (carrier data false c x))) :
    Nonempty (Derivation body Γ (carrier data false c y)) :=
  transportFamily (fun _ v => carrier data false c v)
    (fun _ _ v ts => carrierSubst data false c v ts) x y same held

theorem transportTyped (h : Program 2) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (x y : OTerm α) (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (typedAt h σ x))) :
    Nonempty (Derivation body Γ (typedAt h σ y)) :=
  transportFamily (fun _ v => typedAt h σ v) (fun _ _ v ts => typedSubst h σ v ts) x y same held

theorem transportComputable (p : Program 3) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (x y : OTerm α) (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (formula p σ x))) :
    Nonempty (Derivation body Γ (formula p σ y)) :=
  transportFamily (fun _ v => formula p σ v) (fun _ _ v ts => computableSubst p σ v ts) x y same held

theorem transportAtom (test : Program 1) (x y : OTerm α)
    (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (atom test x))) :
    Nonempty (Derivation body Γ (atom test y)) :=
  transportFamily (fun _ v => atom test v) (fun _ _ v ts => atomSubst test v ts) x y same held

theorem transportArguments (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x y : OTerm α)
    (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (argumentsComputable p h P types x))) :
    Nonempty (Derivation body Γ (argumentsComputable p h P types y)) :=
  transportFamily (fun _ v => argumentsComputable p h P types v)
    (fun _ _ v ts => argumentsSubst p h P types v ts) x y same held

theorem lexSubst (Q : ConstructorPrograms) (y x : OTerm α) (ts : α → OTerm β) :
    (lexBelow Q y x).subst (fun a => emb (ts a)) = lexBelow Q (y.subst ts) (x.subst ts) := by
  simp only [lexBelow, programSubst, binaryVecSubst, sucSubst, zSubst]

theorem smallerSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (Q : ConstructorPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (ts : α → OTerm β) :
    (smaller data c p h P Q types x).subst (fun a => emb (ts a)) =
      smaller data c p h P Q types (x.subst ts) := by
  unfold smaller
  apply layerSubstOf
  simp only [lexSubst, liftSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem smallerRename (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (Q : ConstructorPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (j : α → β) :
    (smaller data c p h P Q types x).relabel j = smaller data c p h P Q types (x.relabel j) :=
  relabelOfSubst j (by rw [smallerSubst, ← termRelabelAsSubst])

theorem transportSmaller (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (Q : ConstructorPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x y : OTerm α)
    (same : Nonempty (Derivation body Γ (eqn x y)))
    (held : Nonempty (Derivation body Γ (smaller data c p h P Q types x))) :
    Nonempty (Derivation body Γ (smaller data c p h P Q types y)) :=
  transportFamily (fun _ v => smaller data c p h P Q types v)
    (fun _ _ v ts => smallerSubst data c p h P Q types v ts) x y same held

theorem oneInputRename (a : OTerm α) (j : α → β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).relabel j) = ![a.relabel j] := by
  funext i
  exact Fin.cases rfl (fun e => Fin.elim0 e) i

theorem threeInputsRename (a b d : OTerm α) (j : α → β) :
    (fun i : Fin 3 => ((![a,b,d] : Fin 3 → OTerm α) i).relabel j) =
      ![a.relabel j,b.relabel j,d.relabel j] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e))) i

theorem fiveInputsRename (a b d e f : OTerm α) (j : α → β) :
    (fun i : Fin 5 => ((![a,b,d,e,f] : Fin 5 → OTerm α) i).relabel j) =
      ![a.relabel j,b.relabel j,d.relabel j,e.relabel j,f.relabel j] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun e => Fin.elim0 e))))) i

end Calculus

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The edge reports move along a renaming. -/
theorem renameReports {A : InstalledWindow S K W} {c : Nat} {τ : Ty} {α β : Type}
    {Γ : List (Formula α)} {ctx ty q w r src dst : OTerm α}
    (h : EdgeReports A c τ Γ ctx ty q w r src dst) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    EdgeReports A c τ Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j)
      (r.relabel j) (src.relabel j) (dst.relabel j) where
  typeCode := moved h.typeCode j Δ keep (by rw [eqnRelabel, numeralRename])
  contextValid := moved h.contextValid j Δ keep
    (by rw [programRename, sucRelabel, zRelabel, oneInputRename])
  typeValid := moved h.typeValid j Δ keep
    (by rw [programRename, sucRelabel, zRelabel, oneInputRename])
  raw := moved h.raw j Δ keep (by rw [programRename, sucRelabel, zRelabel, fiveInputsRename])
  before := moved h.before j Δ keep (by rw [programRename, sucRelabel, threeInputsRename])
  after := moved h.after j Δ keep (by rw [programRename, sucRelabel, threeInputsRename])
  targetCarrier := moved h.targetCarrier j Δ keep (by rw [carrierRename, renameAddress])
  targetType := moved h.targetType j Δ keep (by rw [typedRename, renameAddress])

/-- The source facts move along a renaming. -/
theorem renameFacts {A : InstalledWindow S K W} {c : Nat} {P : StackPrograms}
    {Q : ConstructorPrograms} {τ : Ty} {α β : Type} {Γ : List (Formula α)} {x : OTerm α}
    (h : SourceFacts A c P Q τ Γ x) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) : SourceFacts A c P Q τ Δ (x.relabel j) where
  carried := moved h.carried j Δ keep (carrierRename _ _ _ _ _)
  typed := moved h.typed j Δ keep (typedRename _ _ _ _)
  head := moved h.head j Δ keep (atomRename' _ _ _)
  arguments := moved h.arguments j Δ keep (argumentsRename _ _ _ _ _ _)
  smaller := moved h.smaller j Δ keep (smallerRename _ _ _ _ _ _ _ _ _)

/-- The source facts move along a derived equation of addresses. -/
theorem transportFacts {A : InstalledWindow S K W} {c : Nat} {P : StackPrograms}
    {Q : ConstructorPrograms} {τ : Ty} {α : Type} {Γ : List (Formula α)} {x y : OTerm α}
    (h : SourceFacts A c P Q τ Γ x) (same : D A.presentation c Γ (eqn x y)) :
    SourceFacts A c P Q τ Γ y where
  carried := transportCarrier _ _ x y same h.carried
  typed := transportTyped _ _ x y same h.typed
  head := transportAtom _ x y same h.head
  arguments := transportArguments _ _ _ _ x y same h.arguments
  smaller := transportSmaller _ _ _ _ _ _ _ x y same h.smaller

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
