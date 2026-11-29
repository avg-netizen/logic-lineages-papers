module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (programRename compositionValue valueUnique successorValue projectionValue outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm zeroNeSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldCellTargets (certifiedCell)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairGraphProof (consGraph consEquation)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem pairTapeRename {β : Type} (a b : OTerm α) (j : α → β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).relabel j) = ![a.relabel j,b.relabel j] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i

private theorem consReport {n : Nat} (p q : Program n) (a b : OTerm α) (xs : Fin n → OTerm α)
    (h₁ : D B Γ (programGraph p a xs)) (h₂ : D B Γ (programGraph q b xs)) :
    D B Γ (programGraph (consOf p q) (rawCons a b) xs) := by
  unfold consOf
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0)) (rawCons a b) xs ![a,b] (consGraph a b)
  intro i
  exact Fin.cases h₁ (Fin.cases h₂ (fun e => Fin.elim0 e)) i

private theorem frameReport (a k b : OTerm α) :
    D B Γ (programGraph emitChildren (frameValueTerm a k b) ![rawCons a b,k]) := by
  let xs : Fin 2 → OTerm α := ![rawCons a b,k]
  obtain ⟨read⟩ := (canonicalCell (body:=B) (Γ:=Γ) a b)
  have h := Derivation.conjunctionRight read
  have original (p : Program 1) (v : OTerm α) (g : D B Γ (programGraph p v ![rawCons a b])) :
      D B Γ (programGraph (.composition p ![.projection 0]) v xs) := by
    apply compositionValue p ![.projection 0] v xs ![rawCons a b] g
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  have aValue := original cellHead a ⟨Derivation.conjunctionLeft h⟩
  have bValue := original cellTail b ⟨Derivation.conjunctionRight h⟩
  let tail := consOf (.composition cellTail ![.projection 0]) (constantZero 2)
  let mid := consOf (.projection 1) tail
  let fields := consOf (.composition cellHead ![.projection 0]) mid
  let raw := rawCons a (rawCons k (rawCons b z))
  have rTail : D B Γ (programGraph tail (rawCons b z) xs) :=
    consReport _ _ b z xs bValue (constantZeroValue xs)
  have rMid : D B Γ (programGraph mid (rawCons k (rawCons b z)) xs) :=
    consReport _ _ k _ xs (projectionValue 1 xs) rTail
  have rFields : D B Γ (programGraph fields raw xs) := consReport _ _ a _ xs aValue rMid
  change D B Γ (programGraph (.composition .succ (fun _ => fields)) (suc raw) xs)
  apply compositionValue .succ (fun _ => fields) (suc raw) xs ![raw] (successorValue ![raw])
  intro i
  obtain rfl := Fin.eq_zero i
  exact rFields

theorem exact_ContextChildFrameIntro : ContextChildFrameIntro := by
  intro slot B α Γ q w r a k b focus child
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let ys : Fin 2 → OTerm α := ![rawCons a b,k]
  let control : Program 2 := .projection 0
  have test : D B Γ (programGraph control (suc (pairTerm a b)) ys) := projectionValue 0 ys
  have emit : D B Γ (programGraph (branch control (constantZero 2) emitChildren) (frameValueTerm a k b) ys) :=
    successorBranchIntro control (constantZero 2) emitChildren _ (pairTerm a b) ys test (frameReport a k b)
  apply compositionValue _ ![pairedChildren slot,frameSlot 1 1] _ xs ys emit
  intro i
  exact Fin.cases focus (Fin.cases child (fun e => Fin.elim0 e)) i

private theorem positiveBranch {n : Nat} (control yes : Program n) (xs : Fin n → OTerm α)
    (out : OTerm α) (goal : Formula α)
    (report : D B Γ (programGraph (branch control (constantZero n) yes) (suc out) xs))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph control (suc v) (fun i => (xs i).relabel j)) →
      D B Δ (programGraph yes (suc (out.relabel j)) (fun i => (xs i).relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply optionGraphCases control xs goal
  · intro β j Δ keep zero
    let ys := fun i => (xs i).relabel j
    have moved := renameInto report j Δ keep
    simp only [programRename,sucRelabel] at moved
    have bad := zeroBranchElim control (constantZero n) yes (suc (out.relabel j)) ys zero moved
    obtain ⟨eq⟩ := valueUnique (constantZero n) z (suc (out.relabel j)) ys (constantZeroValue ys) bad
    exact ⟨Derivation.explosion (zeroNeSuc eq)⟩
  · intro β j Δ v keep positive
    let ys := fun i => (xs i).relabel j
    have moved := renameInto report j Δ keep
    simp only [programRename,sucRelabel] at moved
    exact use β j Δ v keep positive
      (successorBranchElim control (constantZero n) yes (suc (out.relabel j)) v ys positive moved)

private theorem focusPairShape (p o : OTerm α) (goal : Formula α)
    (report : D B Γ (programGraph focusedPair (suc o) ![p]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc (o.relabel j)) (rawCons a b)) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply positiveBranch (conjunction bothCells (equalField cellTail)) (pairFields cellHead) ![p] o goal report
  intro β j Δ v keep _ selected
  let ys := fun i : Fin 1 => ((![p] : Fin 1 → OTerm α) i).relabel j
  let getA := NumberedWindowInternalSparsePathEnvelope.applyUnary cellHead cellHead
  let getB := NumberedWindowInternalSparsePathEnvelope.applyUnary cellHead cellTail
  apply programCompositionCases fieldCons (Fin.cons getA (Fin.cons getB Fin.elim0))
    (suc (o.relabel j)) ys (goal.relabel j) selected
  intro γ k zs Θ stay cons _
  let a := zs 0
  let b := zs 1
  have view : (![a,b] : Fin 2 → OTerm γ) = zs := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun e => Fin.elim0 e)) i
  rw [← view,sucRelabel,Term.relabel_relabel] at cons
  rw [formulaRelabelComposition]
  apply use γ (k ∘ j) Θ a b _ (consEquation _ a b cons)
  intro f mem
  simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f mem)

private theorem pairedShape (slot : Nat) (q w r o : OTerm α) (goal : Formula α)
    (report : D B Γ (programGraph (pairedChildren slot) (suc o) ![q,w,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc (o.relabel j)) (rawCons a b)) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCompositionCases contextFocus ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
    (suc o) ![q,w,r] goal report
  intro β j ys Δ stay focus _
  rw [sucRelabel] at focus
  apply programCompositionCases focusedPair (fun _ : Fin 1 => pairedPrefix) (suc (o.relabel j)) ys
    (goal.relabel j) focus
  intro γ k zs Θ keep selected _
  have tape : (![zs 0] : Fin 1 → OTerm γ) = zs := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [← tape,sucRelabel,Term.relabel_relabel] at selected
  apply focusPairShape (zs 0) (o.relabel (k ∘ j)) ((goal.relabel j).relabel k) selected
  intro δ l Ω a b keep₃ eq
  rw [formulaRelabelComposition,formulaRelabelComposition]
  have joined (f : Formula α) (mem : f ∈ Γ) : f.relabel (l ∘ k ∘ j) ∈ Ω := by
    simpa only [formulaRelabelComposition,Function.comp_assoc] using
      keep₃ _ (keep _ (stay f mem))
  exact use δ (l ∘ k ∘ j) Ω a b joined (by simpa only [Term.relabel_relabel,Function.comp_assoc] using eq)

theorem exact_ContextChildFrameParts : ContextChildFrameParts := by
  intro slot B α Γ q w r n goal held use
  let control : Program 2 := .projection 0
  let emit := branch control (constantZero 2) emitChildren
  let read := ![pairedChildren slot,frameSlot 1 1]
  apply programCompositionCases emit read (suc n) ![q,w,r] goal held
  intro β j ys Δ keep built fields
  have report : D B Δ (programGraph emit (suc (n.relabel j)) ys) := by
    simpa only [sucRelabel] using built
  apply positiveBranch control emitChildren ys (n.relabel j) (goal.relabel j) report
  intro γ k Θ p stay positive _
  let j₁ := k ∘ j
  let zs : Fin 2 → OTerm γ := fun i => (ys i).relabel k
  have code := valueUnique control (zs 0) (suc p) zs (projectionValue 0 zs) positive
  have rel (i : Fin 2) := renameInto (fields i) k Θ stay
  simp only [programRename,Term.relabel_relabel,tripleInputsRename] at rel
  let xs : Fin 3 → OTerm γ := ![q.relabel j₁,w.relabel j₁,r.relabel j₁]
  have pair : D B Θ (programGraph (pairedChildren slot) (suc p) xs) :=
    outputTransport (pairedChildren slot) (zs 0) (suc p) xs code (rel 0)
  apply pairedShape slot (q.relabel j₁) (w.relabel j₁) (r.relabel j₁) p
    ((goal.relabel j).relabel k) pair
  intro δ l Ω a b keep₃ eq
  let m := l ∘ j₁
  let w' := (zs 1).relabel l
  let xs' : Fin 3 → OTerm δ := ![q.relabel m,w.relabel m,r.relabel m]
  have picked := renameInto pair l Ω keep₃
  rw [programRename,sucRelabel,tripleInputsRename] at picked
  simp only [j₁,Term.relabel_relabel,Function.comp_assoc] at picked
  have focus : D B Ω (programGraph (pairedChildren slot) (rawCons a b) xs') :=
    outputTransport (pairedChildren slot) (suc (p.relabel l)) (rawCons a b) xs' eq picked
  have witness : D B Ω (programGraph (frameSlot 1 1) w' xs') := by
    have moved := renameInto (rel 1) l Ω keep₃
    simpa only [programRename,tripleInputsRename,Term.relabel_relabel,j₁,Function.comp_assoc,
      read,Matrix.cons_val_one,Matrix.cons_val_zero,w',zs,xs',m] using moved
  have output := exact_ContextChildFrameIntro slot B δ Ω (q.relabel m) (w.relabel m) (r.relabel m) a w' b focus witness
  have report₁ := renameInto held j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at report₁
  have report₂ := renameInto report₁ k Θ stay
  simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at report₂
  have report₃ := renameInto report₂ l Ω keep₃
  simp only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel] at report₃
  have equation := valueUnique (childFrame slot) (suc (n.relabel m)) (frameValueTerm a w' b) xs' report₃ output
  have joined (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,j₁,formulaRelabelComposition,Function.comp_assoc] using
      keep₃ _ (stay _ (keep f mem))
  rw [formulaRelabelComposition,formulaRelabelComposition]
  exact use δ m Ω a w' b joined equation focus witness

#print axioms exact_ContextChildFrameIntro
#print axioms exact_ContextChildFrameParts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenProofV1
