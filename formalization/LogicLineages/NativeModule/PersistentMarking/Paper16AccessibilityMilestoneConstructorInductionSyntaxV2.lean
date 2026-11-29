module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.ConditionalUpperUniformInstanceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Syntax support for the lexicographic induction (L) of the constructor case
(`Paper16AccessibilityMilestoneConstructorInductionTargetsV2`; Fable C2, 28 November 2026; plan
`verification/local-fable-trio-2026-11-27/fableC/H2-SOURCE-MAP.md`).

* substitution and renaming laws for the coordinate atoms (`rankIs`, `baseOf`, `extrasOf`,
  `labelBelow`), for `argumentsComputable` and `typedComputable`, and for `layer` relative to a
  law for its condition (`layerSubstOf`, `layerApplyOf`);
* the three invariants of the nested inductions, each a `layer`:
  `theta2 r mb` (rank `r`, base `mb`), `theta3 r mb n` (… and label below `n`),
  `theta4 top r mb n me` (… label below `n + 1` or ω, extras `me`);
* the descent formulas of the two slice inductions (`descend2`, `descend4`) with the shape of
  the slice-induction premise (`theta2Shape`, `theta4Shape`), and `labAll` (all finite labels);
* `labHyp top` — the label hypothesis of the extras layer: `theta3` at the label bound for a
  finite label, `labAll` for the label ω.

No arithmetic. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalAccessibilityRulesSyntaxProof (edgeSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalSliceInduction (sliceBody)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z eqn sucSubst zSubst sucRelabel bindEmbedding varBind liftBind nextTerm nextEmbedding
    nextLift)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof
  (programSubst allEmbeddedSubst liftTermSubst numeralSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.SourcePresentation (Data sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalProbeTargets (typedAt)
open ConditionalUpperUniformInstanceProof (carrierSubst)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2

/-- The label condition of the extras layer: ω (`top = true`), or finite and below `n + 1`. -/
def lab (Q : ConstructorPrograms) (top : Bool) {α : Type} (n v : OTerm α) : Formula α :=
  match top with
  | true => atom Q.omega v
  | false => labelBelow Q (suc n) v

section Syntax
variable {α β : Type}

/-- A renaming law from a substitution law. -/
theorem relabelOfSubst {F : Formula α} {G : Formula β} (j : α → β)
    (h : F.subst (fun a => emb (.var (j a))) = G) : F.relabel j = G := by
  rw [formulaRelabelAsSubst]
  exact h

/-! ### Coordinate atoms -/

theorem rankIsSubst (Q : ConstructorPrograms) (r : Nat) (x : OTerm α) (ts : α → OTerm β) :
    (rankIs Q r x).subst (fun a => emb (ts a)) = rankIs Q r (x.subst ts) := by
  simp only [rankIs, programSubst, unaryVecSubst, numeralSubst]

theorem baseOfSubst (Q : ConstructorPrograms) (x m : OTerm α) (ts : α → OTerm β) :
    (baseOf Q x m).subst (fun a => emb (ts a)) = baseOf Q (x.subst ts) (m.subst ts) := by
  simp only [baseOf, programSubst, unaryVecSubst]

theorem extrasOfSubst (Q : ConstructorPrograms) (x m : OTerm α) (ts : α → OTerm β) :
    (extrasOf Q x m).subst (fun a => emb (ts a)) = extrasOf Q (x.subst ts) (m.subst ts) := by
  simp only [extrasOf, programSubst, unaryVecSubst]

theorem labelBelowSubst (Q : ConstructorPrograms) (n x : OTerm α) (ts : α → OTerm β) :
    (labelBelow Q n x).subst (fun a => emb (ts a)) = labelBelow Q (n.subst ts) (x.subst ts) := by
  simp only [labelBelow, programSubst, binaryVecSubst, sucSubst, zSubst]

theorem labSubst (Q : ConstructorPrograms) (top : Bool) (n x : OTerm α) (ts : α → OTerm β) :
    (lab Q top n x).subst (fun a => emb (ts a)) = lab Q top (n.subst ts) (x.subst ts) := by
  cases top
  · change (labelBelow Q (suc n) x).subst (fun a => emb (ts a)) =
      labelBelow Q (suc (n.subst ts)) (x.subst ts)
    rw [labelBelowSubst, sucSubst]
  · exact atomSubst Q.omega x ts

theorem rankIsRename (Q : ConstructorPrograms) (r : Nat) (x : OTerm α) (j : α → β) :
    (rankIs Q r x).relabel j = rankIs Q r (x.relabel j) :=
  relabelOfSubst j (by rw [rankIsSubst, ← termRelabelAsSubst])

theorem baseOfRename (Q : ConstructorPrograms) (x m : OTerm α) (j : α → β) :
    (baseOf Q x m).relabel j = baseOf Q (x.relabel j) (m.relabel j) :=
  relabelOfSubst j (by rw [baseOfSubst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem extrasOfRename (Q : ConstructorPrograms) (x m : OTerm α) (j : α → β) :
    (extrasOf Q x m).relabel j = extrasOf Q (x.relabel j) (m.relabel j) :=
  relabelOfSubst j (by rw [extrasOfSubst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem labelBelowRename (Q : ConstructorPrograms) (n x : OTerm α) (j : α → β) :
    (labelBelow Q n x).relabel j = labelBelow Q (n.relabel j) (x.relabel j) :=
  relabelOfSubst j (by rw [labelBelowSubst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem labelSucRename (Q : ConstructorPrograms) (n x : OTerm α) (j : α → β) :
    (labelBelow Q (suc n) x).relabel j = labelBelow Q (suc (n.relabel j)) (x.relabel j) := by
  rw [labelBelowRename, sucRelabel]

/-! ### Argument condition and computability at every type -/

theorem argumentOfSubst (P : StackPrograms) (x a : OTerm α) (ts : α → OTerm β) :
    (argumentOf P x a).subst (fun a => emb (ts a)) = argumentOf P (x.subst ts) (a.subst ts) := by
  simp only [argumentOf, programSubst, binaryVecSubst, sucSubst, zSubst]

theorem argumentsAtSubst (p : Program 3) (h : Program 2) (P : StackPrograms)
    (σ : LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (ts : α → OTerm β) :
    (argumentsAt p h P σ x).subst (fun a => emb (ts a)) = argumentsAt p h P σ (x.subst ts) := by
  unfold argumentsAt argumentsMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, argumentOfSubst, typedSubst, computableSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem argumentsSubst (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (ts : α → OTerm β) :
    (argumentsComputable p h P types x).subst (fun a => emb (ts a)) =
      argumentsComputable p h P types (x.subst ts) := by
  unfold argumentsComputable
  rw [conjunctionOfSubst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro σ _
  exact argumentsAtSubst p h P σ x ts

theorem argumentsRename (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (j : α → β) :
    (argumentsComputable p h P types x).relabel j =
      argumentsComputable p h P types (x.relabel j) :=
  relabelOfSubst j (by rw [argumentsSubst, ← termRelabelAsSubst])

theorem typedRowSubst (p : Program 3) (h : Program 2)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (ts : α → OTerm β) :
    ((typedAt h τ x).imp (formula p τ x)).subst (fun a => emb (ts a)) =
      (typedAt h τ (x.subst ts)).imp (formula p τ (x.subst ts)) := by
  rw [impSubst, typedSubst, computableSubst]

theorem typedComputableSubst (p : Program 3) (h : Program 2)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (ts : α → OTerm β) :
    (typedComputable p h types x).subst (fun a => emb (ts a)) =
      typedComputable p h types (x.subst ts) := by
  unfold typedComputable
  rw [conjunctionOfSubst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro τ _
  exact typedRowSubst p h τ x ts

theorem typedComputableRename (p : Program 3) (h : Program 2)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (x : OTerm α) (j : α → β) :
    (typedComputable p h types x).relabel j = typedComputable p h types (x.relabel j) :=
  relabelOfSubst j (by rw [typedComputableSubst, ← termRelabelAsSubst])

/-! ### Layers -/

/-- Substitution in a layer, relative to the substitution law of its condition. -/
theorem layerSubstOf (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (rest : Formula (α ⊕ Fin 1))
    (rest' : Formula (β ⊕ Fin 1)) (ts : α → OTerm β)
    (hr : rest.subst (fun a => emb (Sum.elim (fun x => (ts x).relabel Sum.inl)
      (fun i : Fin 1 => (FirstOrder.Language.Term.var (.inr i) : OTerm (β ⊕ Fin 1))) a)) = rest') :
    (layer data c p h P types rest).subst (fun a => emb (ts a)) =
      layer data c p h P types rest' := by
  subst hr
  unfold layer layerMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, carrierSubst, atomSubst, argumentsSubst,
    typedComputableSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

variable (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
  (Q : ConstructorPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)

/-- Base layer invariant: constructors of rank `r` with base multiset `mb`. -/
def theta2 (r : Nat) (mb : OTerm α) : Formula α :=
  layer data c p h P types
    (rankIs Q r (.var (.inr 0)) ⊓ baseOf Q (.var (.inr 0)) (mb.relabel Sum.inl))

/-- Label layer invariant: … and a finite label below `n`. -/
def theta3 (r : Nat) (mb n : OTerm α) : Formula α :=
  layer data c p h P types
    (rankIs Q r (.var (.inr 0)) ⊓ (baseOf Q (.var (.inr 0)) (mb.relabel Sum.inl) ⊓
      labelBelow Q (n.relabel Sum.inl) (.var (.inr 0))))

/-- Extras layer invariant: … label below `n + 1` (or ω when `top`), extra multiset `me`. -/
def theta4 (top : Bool) (r : Nat) (mb n me : OTerm α) : Formula α :=
  layer data c p h P types
    (rankIs Q r (.var (.inr 0)) ⊓ (baseOf Q (.var (.inr 0)) (mb.relabel Sum.inl) ⊓
      (lab Q top (n.relabel Sum.inl) (.var (.inr 0)) ⊓
        extrasOf Q (.var (.inr 0)) (me.relabel Sum.inl))))

theorem theta2Subst (r : Nat) (mb : OTerm α) (ts : α → OTerm β) :
    (theta2 data c p h P Q types r mb).subst (fun a => emb (ts a)) =
      theta2 data c p h P Q types r (mb.subst ts) := by
  unfold theta2
  apply layerSubstOf
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem theta3Subst (r : Nat) (mb n : OTerm α) (ts : α → OTerm β) :
    (theta3 data c p h P Q types r mb n).subst (fun a => emb (ts a)) =
      theta3 data c p h P Q types r (mb.subst ts) (n.subst ts) := by
  unfold theta3
  apply layerSubstOf
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, labelBelowSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem theta4Subst (top : Bool) (r : Nat) (mb n me : OTerm α) (ts : α → OTerm β) :
    (theta4 data c p h P Q types top r mb n me).subst (fun a => emb (ts a)) =
      theta4 data c p h P Q types top r (mb.subst ts) (n.subst ts) (me.subst ts) := by
  unfold theta4
  apply layerSubstOf
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, labSubst, extrasOfSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem theta2Rename (r : Nat) (mb : OTerm α) (j : α → β) :
    (theta2 data c p h P Q types r mb).relabel j =
      theta2 data c p h P Q types r (mb.relabel j) :=
  relabelOfSubst j (by rw [theta2Subst, ← termRelabelAsSubst])

theorem theta3Rename (r : Nat) (mb n : OTerm α) (j : α → β) :
    (theta3 data c p h P Q types r mb n).relabel j =
      theta3 data c p h P Q types r (mb.relabel j) (n.relabel j) :=
  relabelOfSubst j (by rw [theta3Subst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem theta4Rename (top : Bool) (r : Nat) (mb n me : OTerm α) (j : α → β) :
    (theta4 data c p h P Q types top r mb n me).relabel j =
      theta4 data c p h P Q types top r (mb.relabel j) (n.relabel j) (me.relabel j) :=
  relabelOfSubst j (by
    rw [theta4Subst, ← termRelabelAsSubst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem theta2Instance (r : Nat) (t : OTerm α) :
    instantiate (theta2 data c p h P Q types r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb t) =
      theta2 data c p h P Q types r t := by
  unfold instantiate
  rw [bindEmbedding, theta2Subst, varBind]

theorem theta4Instance (top : Bool) (r : Nat) (mb n t : OTerm α) :
    instantiate (theta4 data c p h P Q types top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
        (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb t) =
      theta4 data c p h P Q types top r mb n t := by
  unfold instantiate
  simp only [bindEmbedding, theta4Subst, liftBind, varBind]

theorem theta3Zero (r : Nat) (mb : OTerm α) :
    instantiate (theta3 data c p h P Q types r (mb.relabel Sum.inl)
        (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb z) =
      theta3 data c p h P Q types r mb z := by
  unfold instantiate
  simp only [bindEmbedding, theta3Subst, liftBind, varBind]

theorem theta3Succ (r : Nat) (mb : OTerm α) :
    successorInstance (theta3 data c p h P Q types r (mb.relabel Sum.inl)
        (.var (.inr 0) : OTerm (α ⊕ Fin 1))) =
      theta3 data c p h P Q types r (mb.relabel Sum.inl)
        (suc (.var (.inr 0) : OTerm (α ⊕ Fin 1))) := by
  simp only [successorInstance, nextEmbedding, theta3Subst, nextTerm, nextLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

/-! ### Descent formulas and the label hypothesis -/

/-- The induction hypothesis of the base slice induction. -/
def descend2 (r : Nat) (mb : OTerm α) : Formula α :=
  allOne ((edge data true c (mb.relabel Sum.inl) (.var (.inr 0))).imp
    (theta2 data c p h P Q types r (.var (.inr 0))))

/-- The induction hypothesis of the extras slice induction. -/
def descend4 (top : Bool) (r : Nat) (mb n me : OTerm α) : Formula α :=
  allOne ((edge data true c (me.relabel Sum.inl) (.var (.inr 0))).imp
    (theta4 data c p h P Q types top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
      (.var (.inr 0))))

/-- The label invariant at every finite bound. -/
def labAll (r : Nat) (mb : OTerm α) : Formula α :=
  allOne (theta3 data c p h P Q types r (mb.relabel Sum.inl) (.var (.inr 0)))

/-- The label hypothesis of the extras layer. -/
def labHyp (top : Bool) (r : Nat) (mb n : OTerm α) : Formula α :=
  match top with
  | true => labAll data c p h P Q types r mb
  | false => theta3 data c p h P Q types r mb n

theorem descend2Subst (r : Nat) (mb : OTerm α) (ts : α → OTerm β) :
    (descend2 data c p h P Q types r mb).subst (fun a => emb (ts a)) =
      descend2 data c p h P Q types r (mb.subst ts) := by
  simp only [descend2, allEmbeddedSubst, impSubst, edgeSubst, theta2Subst, liftTermSubst]
  rfl

theorem descend4Subst (top : Bool) (r : Nat) (mb n me : OTerm α) (ts : α → OTerm β) :
    (descend4 data c p h P Q types top r mb n me).subst (fun a => emb (ts a)) =
      descend4 data c p h P Q types top r (mb.subst ts) (n.subst ts) (me.subst ts) := by
  simp only [descend4, allEmbeddedSubst, impSubst, edgeSubst, theta4Subst, liftTermSubst]
  rfl

theorem labAllSubst (r : Nat) (mb : OTerm α) (ts : α → OTerm β) :
    (labAll data c p h P Q types r mb).subst (fun a => emb (ts a)) =
      labAll data c p h P Q types r (mb.subst ts) := by
  simp only [labAll, allEmbeddedSubst, theta3Subst, liftTermSubst]
  rfl

theorem descend2Rename (r : Nat) (mb : OTerm α) (j : α → β) :
    (descend2 data c p h P Q types r mb).relabel j =
      descend2 data c p h P Q types r (mb.relabel j) :=
  relabelOfSubst j (by rw [descend2Subst, ← termRelabelAsSubst])

theorem descend4Rename (top : Bool) (r : Nat) (mb n me : OTerm α) (j : α → β) :
    (descend4 data c p h P Q types top r mb n me).relabel j =
      descend4 data c p h P Q types top r (mb.relabel j) (n.relabel j) (me.relabel j) :=
  relabelOfSubst j (by
    rw [descend4Subst, ← termRelabelAsSubst, ← termRelabelAsSubst, ← termRelabelAsSubst])

theorem labAllRename (r : Nat) (mb : OTerm α) (j : α → β) :
    (labAll data c p h P Q types r mb).relabel j =
      labAll data c p h P Q types r (mb.relabel j) :=
  relabelOfSubst j (by rw [labAllSubst, ← termRelabelAsSubst])

theorem labHypRename (top : Bool) (r : Nat) (mb n : OTerm α) (j : α → β) :
    (labHyp data c p h P Q types top r mb n).relabel j =
      labHyp data c p h P Q types top r (mb.relabel j) (n.relabel j) := by
  cases top
  · exact theta3Rename data c p h P Q types r mb n j
  · exact labAllRename data c p h P Q types r mb j

/-- The premise of the base slice induction is the multiset carrier with the descent formula. -/
theorem theta2Shape (r : Nat) :
    replacedBody (sliceBody data c true)
        (theta2 data c p h P Q types r (.var (.inr 0) : OTerm (α ⊕ Fin 1))) =
      carrier data true c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
        descend2 data c p h P Q types r (.var (.inr 0) : OTerm (α ⊕ Fin 1)) := by
  rw [ID1Completion.InternalSliceInductionSyntaxProof.sliceReplacement]
  unfold PositiveArithmeticPredicateSubstitution.liftPredicateFormula
  rw [theta2Rename]
  rfl

/-- The premise of the extras slice induction, with the base and the label bound as
parameters. -/
theorem theta4Shape (top : Bool) (r : Nat) (mb n : OTerm α) :
    replacedBody (sliceBody data c true)
        (theta4 data c p h P Q types top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
          (.var (.inr 0) : OTerm (α ⊕ Fin 1))) =
      carrier data true c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
        descend4 data c p h P Q types top r (mb.relabel Sum.inl) (n.relabel Sum.inl)
          (.var (.inr 0) : OTerm (α ⊕ Fin 1)) := by
  rw [ID1Completion.InternalSliceInductionSyntaxProof.sliceReplacement]
  unfold PositiveArithmeticPredicateSubstitution.liftPredicateFormula descend4
  rw [theta4Rename]
  simp only [FirstOrder.Language.Term.relabel_relabel]
  rfl

end Syntax

section Use
variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- One instance of a layer, relative to the instance of its condition. -/
theorem layerApplyOf (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (rest : Formula (α ⊕ Fin 1)) (x : OTerm α) (restx : Formula α)
    (hr : rest.subst (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![x] a)) = restx)
    (all : Nonempty (Derivation body Γ (layer data c p h P types rest)))
    (held : Nonempty (Derivation body Γ (carrier data false c x)))
    (isHead : Nonempty (Derivation body Γ (atom P.head x)))
    (args : Nonempty (Derivation body Γ (argumentsComputable p h P types x)))
    (more : Nonempty (Derivation body Γ restx)) :
    Nonempty (Derivation body Γ (typedComputable p h types x)) := by
  subst hr
  have at' := elimination body α 1 Γ (layerMatrix data c p h P types rest)
    (fun i => emb (![x] i)) all
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![x] i)) :
      α ⊕ Fin 1 → ID1Completion.InternalCalculus.Term α) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![x] a)) := by
    funext a
    cases a <;> rfl
  rw [he] at at'
  unfold layerMatrix at at'
  simp only [impSubst, conjunctionSubst, carrierSubst, atomSubst, argumentsSubst,
    typedComputableSubst, FirstOrder.Language.Term.subst, Sum.elim_inr] at at'
  exact mp at' (andI held (andI isHead (andI args more)))

variable (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
  (Q : ConstructorPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)

/-- One instance of the base layer invariant. -/
theorem theta2Apply (r : Nat) (mb x : OTerm α)
    (all : Nonempty (Derivation body Γ (theta2 data c p h P Q types r mb)))
    (held : Nonempty (Derivation body Γ (carrier data false c x)))
    (isHead : Nonempty (Derivation body Γ (atom P.head x)))
    (args : Nonempty (Derivation body Γ (argumentsComputable p h P types x)))
    (rank : Nonempty (Derivation body Γ (rankIs Q r x)))
    (base : Nonempty (Derivation body Γ (baseOf Q x mb))) :
    Nonempty (Derivation body Γ (typedComputable p h types x)) := by
  refine layerApplyOf data c p h P types _ x _ ?_ all held isHead args (andI rank base)
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, witnessLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

/-- One instance of the label layer invariant. -/
theorem theta3Apply (r : Nat) (mb n x : OTerm α)
    (all : Nonempty (Derivation body Γ (theta3 data c p h P Q types r mb n)))
    (held : Nonempty (Derivation body Γ (carrier data false c x)))
    (isHead : Nonempty (Derivation body Γ (atom P.head x)))
    (args : Nonempty (Derivation body Γ (argumentsComputable p h P types x)))
    (rank : Nonempty (Derivation body Γ (rankIs Q r x)))
    (base : Nonempty (Derivation body Γ (baseOf Q x mb)))
    (label : Nonempty (Derivation body Γ (labelBelow Q n x))) :
    Nonempty (Derivation body Γ (typedComputable p h types x)) := by
  refine layerApplyOf data c p h P types _ x _ ?_ all held isHead args
    (andI rank (andI base label))
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, labelBelowSubst, witnessLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

/-- One instance of the extras layer invariant. -/
theorem theta4Apply (top : Bool) (r : Nat) (mb n me x : OTerm α)
    (all : Nonempty (Derivation body Γ (theta4 data c p h P Q types top r mb n me)))
    (held : Nonempty (Derivation body Γ (carrier data false c x)))
    (isHead : Nonempty (Derivation body Γ (atom P.head x)))
    (args : Nonempty (Derivation body Γ (argumentsComputable p h P types x)))
    (rank : Nonempty (Derivation body Γ (rankIs Q r x)))
    (base : Nonempty (Derivation body Γ (baseOf Q x mb)))
    (label : Nonempty (Derivation body Γ (lab Q top n x)))
    (extras : Nonempty (Derivation body Γ (extrasOf Q x me))) :
    Nonempty (Derivation body Γ (typedComputable p h types x)) := by
  refine layerApplyOf data c p h P types _ x _ ?_ all held isHead args
    (andI rank (andI base (andI label extras)))
  simp only [conjunctionSubst, rankIsSubst, baseOfSubst, labSubst, extrasOfSubst, witnessLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

/-- The base descent formula at one multiset-smaller code. -/
theorem descend2Apply (r : Nat) (mb t : OTerm α)
    (all : Nonempty (Derivation body Γ (descend2 data c p h P Q types r mb)))
    (step : Nonempty (Derivation body Γ (edge data true c mb t))) :
    Nonempty (Derivation body Γ (theta2 data c p h P Q types r t)) := by
  obtain ⟨proof⟩ := all
  obtain ⟨e⟩ := step
  rw [descend2] at proof
  have inst := Derivation.universalElimination (emb t) proof
  simp only [instantiate, bindEmbedding, impSubst, edgeSubst, theta2Subst, liftBind, varBind]
    at inst
  exact ⟨Derivation.implicationElimination inst e⟩

/-- The extras descent formula at one multiset-smaller code. -/
theorem descend4Apply (top : Bool) (r : Nat) (mb n me t : OTerm α)
    (all : Nonempty (Derivation body Γ (descend4 data c p h P Q types top r mb n me)))
    (step : Nonempty (Derivation body Γ (edge data true c me t))) :
    Nonempty (Derivation body Γ (theta4 data c p h P Q types top r mb n t)) := by
  obtain ⟨proof⟩ := all
  obtain ⟨e⟩ := step
  rw [descend4] at proof
  have inst := Derivation.universalElimination (emb t) proof
  simp only [instantiate, bindEmbedding, impSubst, edgeSubst, theta4Subst, liftBind, varBind]
    at inst
  exact ⟨Derivation.implicationElimination inst e⟩

/-- The label invariant at one finite bound. -/
theorem labAllApply (r : Nat) (mb n : OTerm α)
    (all : Nonempty (Derivation body Γ (labAll data c p h P Q types r mb))) :
    Nonempty (Derivation body Γ (theta3 data c p h P Q types r mb n)) := by
  obtain ⟨proof⟩ := all
  rw [labAll] at proof
  have inst := Derivation.universalElimination (emb n) proof
  simp only [instantiate, bindEmbedding, theta3Subst, liftBind, varBind] at inst
  exact ⟨inst⟩

end Use

#print axioms theta2Shape
#print axioms theta4Shape
#print axioms theta3Succ
#print axioms theta4Apply
#print axioms descend4Apply
#print axioms labAllApply
#print axioms labHypRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
