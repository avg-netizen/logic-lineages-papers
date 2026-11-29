module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport programRename projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
  (exact_OpenLexicalArgsConsSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress slotAddress prependSlot addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
  (exact_OpenPrependSlotShape exact_OpenAddressSlotsCons)
open Paper16AccessibilityMilestoneWrappedJoinedTypedSlotTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotValue (L : Program 3) (types : List Nat) (ctx seed tail address : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) address ![ctx,seed])) :
    D B Γ (programGraph (slotAddress L types) address ![seed,tail,ctx]) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  apply compositionValue (childAddress L types) ![.projection 2,.projection 0] address xs ![ctx,seed] found
  exact fun i => Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j)) i

private theorem absentPrepend (L : Program 3) (types : List Nat) (ctx seed tail x : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) z ![ctx,seed]))
    (same : D B Γ (eqn tail x)) :
    D B Γ (programGraph (prependSlot L types) x ![seed,tail,ctx]) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  exact zeroBranchIntro (slotAddress L types) (.projection 1) _ x xs
    (slotValue L types ctx seed tail z found)
    (outputTransport (.projection 1) tail x xs same (projectionValue 1 xs))

private theorem presentPrepend (L : Program 3) (types : List Nat) (ctx seed tail x n : OTerm α)
    (found : D B Γ (programGraph (childAddress L types) (suc n) ![ctx,seed]))
    (cons : D B Γ (consGraph x (suc n) tail)) :
    D B Γ (programGraph (prependSlot L types) x ![seed,tail,ctx]) := by
  let xs : Fin 3 → OTerm α := ![seed,tail,ctx]
  let P := slotAddress L types
  have selected := slotValue L types ctx seed tail (suc n) found
  apply successorBranchIntro P (.projection 1) _ x n xs selected
  apply compositionValue consCode ![P,.projection 1] x xs
    (Fin.cons (suc n) (Fin.cons tail Fin.elim0)) cons
  exact fun i => Fin.cases selected (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i

private theorem transportConsTail (out head old new : OTerm α)
    (same : D B Γ (eqn old new)) (cons : D B Γ (consGraph out head old)) :
    D B Γ (consGraph out head new) :=
  inputsTransport consCode out
    (Fin.cons head (Fin.cons old Fin.elim0)) (Fin.cons head (Fin.cons new Fin.elim0))
    (fun i => Fin.cases (⟨refl head⟩ : D B Γ (eqn head head))
      (Fin.cases same (fun j => Fin.elim0 j)) i) cons

theorem exact_PrependSlotEqualOfChildTransfer : PrependSlotEqualOfChildTransfer := by
  intro L types B α Γ ctx a b leftTail rightTail x y same left right transfer
  apply exact_OpenPrependSlotShape L types B α Γ a leftTail ctx x (eqn x y) left
  · intro β j Δ keep empty xEq
    rw [eqnRelabel]
    have tails := renameInto same j Δ keep
    rw [eqnRelabel] at tails
    have known := renameInto right j Δ keep
    simp only [programRename,tripleInputsRename] at known
    obtain ⟨t⟩ := tails
    obtain ⟨e⟩ := xEq
    have xAtRight := absentPrepend L types (ctx.relabel j) (b.relabel j)
      (rightTail.relabel j) (x.relabel j) (transfer β j Δ z keep empty) ⟨symm (trans e t)⟩
    exact valueUnique (prependSlot L types) (x.relabel j) (y.relabel j)
      ![b.relabel j,rightTail.relabel j,ctx.relabel j] xAtRight known
  · intro β j Δ n keep found cell
    rw [eqnRelabel]
    have tails := renameInto same j Δ keep
    rw [eqnRelabel] at tails
    have known := renameInto right j Δ keep
    simp only [programRename,tripleInputsRename] at known
    have xAtRight := presentPrepend L types (ctx.relabel j) (b.relabel j)
      (rightTail.relabel j) (x.relabel j) n (transfer β j Δ (suc n) keep found)
      (transportConsTail (x.relabel j) (suc n) (leftTail.relabel j) (rightTail.relabel j) tails cell)
    exact valueUnique (prependSlot L types) (x.relabel j) (y.relabel j)
      ![b.relabel j,rightTail.relabel j,ctx.relabel j] xAtRight known

private theorem lexicalRawTape (P : LexicalPrograms) (ctx raw moved ty : OTerm α)
    (same : D B Γ (eqn raw moved)) (held : D B Γ (lexicalReport P ctx raw ty)) :
    D B Γ (lexicalReport P ctx moved ty) := by
  unfold lexicalReport lexicalWindowReport graph2 programGraph at held ⊢
  apply graphInputTransport B α 2 Γ _ (suc ty) ![ctx,raw] ![ctx,moved] _ held
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl ctx⟩ (Fin.cases same fun j => Fin.elim0 j) i

theorem exact_OpenLexicalAddressSlotsCons : OpenLexicalAddressSlotsCons := by
  intro s F Decl DA R TV HV L types B α Γ ctx raw h t ty scratch tailScratch out goal P A
    shape cell typed run next
  apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B α Γ ctx h t ty goal
    (lexicalRawTape A ctx raw (rawCons h t) ty shape typed)
  intro β j Δ headTy tailTy keep _ head tail
  have newCell := renameInto cell j Δ keep
  rw [consGraphRename] at newCell
  have newRun := renameInto run j Δ keep
  simp only [programRename,binaryInputsRename] at newRun
  apply exact_OpenAddressSlotsCons L types B β Δ (scratch.relabel j) (h.relabel j)
    (tailScratch.relabel j) (ctx.relabel j) (out.relabel j) (goal.relabel j) newCell newRun
  intro γ k Θ mapped stay fold prepend
  have newHead := renameInto head k Θ stay
  have newTail := renameInto tail k Θ stay
  rw [lexicalReportRename] at newHead newTail
  have all : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
    intro f belongs
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f belongs)
  have result := next γ (k ∘ j) Θ (headTy.relabel k) (tailTy.relabel k) mapped all
    (by simpa only [Term.relabel_relabel] using newHead)
    (by simpa only [Term.relabel_relabel] using newTail)
    (by simpa only [Term.relabel_relabel] using fold)
    (by simpa only [Term.relabel_relabel] using prepend)
  simpa only [formulaRelabelComposition] using result

#print axioms exact_PrependSlotEqualOfChildTransfer
#print axioms exact_OpenLexicalAddressSlotsCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotProofV1
