module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Recover equal binder heads from the physical matched-prefix transition.
Frozen target SHA-256 `72f8eb71b90c92c75745afc326daa6f2ba2fd46ead1c7cad803764aea4082aca`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSliceInductionSyntaxProof (eqnRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph consEquation)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFramePackedHeadProofV1 (exact_GoodPackedCellCases)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1 (prefixMatchTest)
open Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (p : Formula α) :=
  Nonempty (Derivation B Γ p)

theorem prefixConsCongr (a b c d : OTerm α) (left : D B Γ (eqn a c)) (right : D B Γ (eqn b d)) :
    D B Γ (eqn (rawCons a b) (rawCons c d)) := by
  have moved := inputsTransport fieldCons (rawCons a b) ![a,b] ![c,d]
    (fun i => Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i) (consGraph a b)
  simpa only [rawCons] using consEquation (rawCons a b) c d moved

private theorem unaryInput (P : Program 1) (out a b : OTerm α)
    (same : D B Γ (eqn a b)) (read : G B Γ P out ![a]) :
    G B Γ P out ![b] := by
  apply inputsTransport P out ![a] ![b] _ read
  intro i
  obtain rfl := Fin.eq_zero i
  exact same

private theorem uncall (P Q : Program 1) (out a b : OTerm α)
    (read : G B Γ (applyUnary P Q) out ![a]) (key : G B Γ Q b ![a]) :
    G B Γ P out ![b] := by
  apply compositionRecover P (fun _ : Fin 1 => Q) out ![a] ![b] read
  intro i
  obtain rfl := Fin.eq_zero i
  exact key

private theorem readTests (src dst : OTerm α)
    (accept : G B Γ prefixMatchTest (suc z) ![rawCons src dst]) :
    G B Γ cellGood (suc z) ![src] ∧ G B Γ cellGood (suc z) ![dst] ∧
      G B Γ (binary equalityTest (applyUnary cellHead cellHead) (applyUnary cellHead cellTail))
        (suc z) ![rawCons src dst] := by
  let p := rawCons src dst
  let gs := applyUnary cellGood cellHead
  let gt := applyUnary cellGood cellTail
  let equal := binary equalityTest (applyUnary cellHead cellHead) (applyUnary cellHead cellTail)
  obtain ⟨overall⟩ := conjunctionRecover cellGood (conjunction gs (conjunction gt equal)) ![p] accept
  obtain ⟨srcOk⟩ := conjunctionRecover gs (conjunction gt equal) ![p] ⟨.conjunctionRight overall⟩
  obtain ⟨dstOk⟩ := conjunctionRecover gt equal ![p] ⟨.conjunctionRight srcOk⟩
  obtain ⟨cells⟩ := canonicalCell (body := B) (Γ := Γ) src dst
  exact ⟨uncall cellGood cellHead (suc z) p src ⟨.conjunctionLeft srcOk⟩
      ⟨.conjunctionLeft (.conjunctionRight cells)⟩,
    uncall cellGood cellTail (suc z) p dst ⟨.conjunctionLeft dstOk⟩
      ⟨.conjunctionRight (.conjunctionRight cells)⟩, ⟨.conjunctionRight dstOk⟩⟩

private theorem equalHeads (src dst h t st dt : OTerm α)
    (source : D B Γ (eqn src (rawCons h st))) (target : D B Γ (eqn dst (rawCons t dt)))
    (test : G B Γ (binary equalityTest (applyUnary cellHead cellHead) (applyUnary cellHead cellTail))
      (suc z) ![rawCons src dst]) : D B Γ (eqn h t) := by
  let initial := rawCons src dst
  let pair := rawCons (rawCons h st) (rawCons t dt)
  let testP := binary equalityTest (applyUnary cellHead cellHead) (applyUnary cellHead cellTail)
  have accepted := unaryInput testP (suc z) initial pair (prefixConsCongr src dst _ _ source target) test
  obtain ⟨outer⟩ := canonicalCell (body := B) (Γ := Γ) (rawCons h st) (rawCons t dt)
  obtain ⟨left⟩ := canonicalCell (body := B) (Γ := Γ) h st
  obtain ⟨right⟩ := canonicalCell (body := B) (Γ := Γ) t dt
  have hd := makeUnary cellHead cellHead h pair (rawCons h st)
    ⟨.conjunctionLeft (.conjunctionRight left)⟩ ⟨.conjunctionLeft (.conjunctionRight outer)⟩
  have tl := makeUnary cellHead cellTail t pair (rawCons t dt)
    ⟨.conjunctionLeft (.conjunctionRight right)⟩ ⟨.conjunctionRight (.conjunctionRight outer)⟩
  apply equalityOfAcceptance h t
  apply compositionRecover equalityTest ![applyUnary cellHead cellHead,applyUnary cellHead cellTail]
    (suc z) ![pair] ![h,t] accepted
  intro i
  exact Fin.cases hd (Fin.cases tl (fun j => Fin.elim0 j)) i

theorem exact_PrefixMatchCases : PrefixMatchCases := by
  intro B α Γ src dst goal accepted use
  have checked := readTests src dst accepted
  apply exact_GoodPackedCellCases B α Γ src goal checked.1
  intro β j Δ h s keep source
  have other := renameInto checked.2.1 j Δ keep
  simp only [programRename,oneRename,sucRelabel,zRelabel] at other
  let t := dst.relabel j
  apply exact_GoodPackedCellCases B β Δ t (goal.relabel j) other
  intro γ k Ξ g r stay target
  let m := k ∘ j
  have retain := keepsComp Γ Δ Ξ j k keep stay
  have first := renameInto source k Ξ stay
  simp only [eqnRename,Term.relabel_relabel,rawConsRename] at first
  have last := renameInto checked.2.2 m Ξ retain
  simp only [programRename,oneRename,sucRelabel,zRelabel,rawConsRename] at last
  have second : D B Ξ (eqn (dst.relabel m) (rawCons g r)) := by
    simpa only [m,t,Term.relabel_relabel] using target
  have heads := equalHeads (src.relabel m) (dst.relabel m) (h.relabel k) g (s.relabel k) r first second last
  have targetSame : D B Ξ (eqn (dst.relabel m) (rawCons (h.relabel k) r)) := by
    obtain ⟨p⟩ := second
    obtain ⟨q⟩ := prefixConsCongr g r (h.relabel k) r (heads.map symm) ⟨refl r⟩
    exact ⟨trans p q⟩
  rw [formulaRelabelComposition]
  exact use γ m Ξ (h.relabel k) (s.relabel k) r retain first targetSame

#print axioms exact_PrefixMatchCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixMatchProofV1
