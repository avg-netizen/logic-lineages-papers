module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceStampProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit nodeAtCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (cellEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsSourceExtras)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsShiftedExtras fAbsDomain fAbsCodomain)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1 (fAbsLabelRename)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceStampProofV1 (exact_OpenFAbsPositiveSourceStamp)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairEqual)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem fields5 {T : Type} (fields : List T) (len : fields.length = 5) :
    ∃ a b c d e, fields = [a,b,c,d,e] := by
  rcases fields with _ | ⟨a,fields⟩ <;> simp at len
  rcases fields with _ | ⟨b,fields⟩ <;> simp at len
  rcases fields with _ | ⟨c,fields⟩ <;> simp at len
  rcases fields with _ | ⟨d,fields⟩ <;> simp at len
  rcases fields with _ | ⟨e,fields⟩ <;> simp_all

private theorem graphMove (P : Program 3) (q w r value : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (old : D B Γ (programGraph P value ![q,w,r])) :
    D B Δ (programGraph P (value.relabel j) ![q.relabel j,w.relabel j,r.relabel j]) := by
  simpa only [programRename,tripleInputsRename] using renameInto old j Δ keep

private theorem recoverAt (P : Program 1) (R : Program 3) (q w r value raw : OTerm α)
    (held : D B Γ (programGraph (.composition P ![R]) value ![q,w,r]))
    (read : D B Γ (programGraph R raw ![q,w,r])) : D B Γ (unary P value raw) := by
  apply compositionRecover P ![R] value ![q,w,r] ![raw] held
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

private theorem numberedCompare (h t k f d c label bs es : OTerm α)
    (head : D B Γ (eqn h f)) (typeEq : D B Γ (eqn t (rawCons d c))) (stamp : D B Γ (eqn k (suc label))) :
    D B Γ (eqn (labelOutput h t k bs es) (labelOutput f (rawCons d c) (suc label) bs es)) := by
  let tail := rawCons bs (rawCons es z)
  have first := (exchangeImagePairEqual k tail (suc label) tail stamp ⟨refl tail⟩).map congSuc
  have second := (exchangeImagePairEqual t (rawCons k tail) (rawCons d c) (rawCons (suc label) tail)
    typeEq first).map congSuc
  have third := (exchangeImagePairEqual h (rawCons t (rawCons k tail)) f (rawCons (rawCons d c) (rawCons (suc label) tail))
    head second).map congSuc
  exact (exchangeImagePairEqual (numeral 5) (rawCons h (rawCons t (rawCons k tail)))
    (numeral 5) (rawCons f (rawCons (rawCons d c) (rawCons (suc label) tail))) ⟨refl _⟩ third).map congSuc

set_option maxHeartbeats 340000 in
theorem exact_OpenFAbsSourceCoordinates : OpenFAbsSourceCoordinates := by
  intro B α Γ q w r f dom cod label lifted full old goal literal parsed use
  refine exact_OpenFAbsPositiveSourceStamp B α Γ q w r label goal literal.positiveLabel literal.lowerLabel ?_
  intro β j Δ keep stamp
  let tape : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
  have shape := moveBit _ q w r j Δ keep literal.sourceShape
  refine nodeAtCases 5 5 0 tape (goal.relabel j) shape ?_
  intro γ k Θ fields stay len eq reports
  obtain ⟨h,t,stamp',bs,es,rfl⟩ := fields5 fields len
  let ren := k ∘ j
  have scope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ mem)
  let q' := q.relabel ren
  let w' := w.relabel ren
  let r' := r.relabel ren
  let atTape : Fin 3 → OTerm γ := ![q',w',r']
  have head : D B Θ (programGraph (frameSlot 0 0) h atTape) :=
    onTape (field 0) 0 h atTape (by
      change D B Θ (unary (field 0) h q')
      have read : D B Θ (unary (field 0) h ((q.relabel j).relabel k)) := reports.1
      simpa only [q',ren,Term.relabel_relabel] using read)
  have ann : D B Θ (programGraph (frameSlot 1 0) t atTape) :=
    onTape (field 1) 0 t atTape (by
      change D B Θ (unary (field 1) t q')
      have read : D B Θ (unary (field 1) t ((q.relabel j).relabel k)) := reports.2.1
      simpa only [q',ren,Term.relabel_relabel] using read)
  have rawStamp : D B Θ (programGraph (frameSlot 2 0) stamp' atTape) :=
    onTape (field 2) 0 stamp' atTape (by
      change D B Θ (unary (field 2) stamp' q')
      have read : D B Θ (unary (field 2) stamp' ((q.relabel j).relabel k)) := reports.2.2.1
      simpa only [q',ren,Term.relabel_relabel] using read)
  have base : D B Θ (programGraph (frameSlot 3 0) bs atTape) :=
    onTape (field 3) 0 bs atTape (by
      change D B Θ (unary (field 3) bs q')
      have read : D B Θ (unary (field 3) bs ((q.relabel j).relabel k)) := reports.2.2.2.1
      simpa only [q',ren,Term.relabel_relabel] using read)
  have extra : D B Θ (programGraph (frameSlot 4 0) es atTape) :=
    onTape (field 4) 0 es atTape (by
      change D B Θ (unary (field 4) es q')
      have read : D B Θ (unary (field 4) es ((q.relabel j).relabel k)) := reports.2.2.2.2.1
      simpa only [q',ren,Term.relabel_relabel] using read)
  have knownHead := graphMove (frameSlot 0 0) q w r f ren Θ scope literal.head
  have knownDom := graphMove fAbsDomain q w r dom ren Θ scope literal.domain
  have knownCod := graphMove fAbsCodomain q w r cod ren Θ scope literal.codomain
  have knownArrow := moveBit _ q w r ren Θ scope literal.arrowShape
  have knownStamp : D B Θ (programGraph (frameSlot 2 0) (suc (label.relabel ren)) atTape) := by
    simpa only [programRename,tripleInputsRename,sucRelabel,Term.relabel_relabel,atTape,q',w',r',ren] using renameInto stamp k Θ stay
  have typeEq := cellEquation t (dom.relabel ren) (cod.relabel ren)
    (recoverAt cellGood (frameSlot 1 0) q' w' r' (suc z) t knownArrow ann)
    (recoverAt cellHead (frameSlot 1 0) q' w' r' (dom.relabel ren) t knownDom ann)
    (recoverAt cellTail (frameSlot 1 0) q' w' r' (cod.relabel ren) t knownCod ann)
  have headEq := valueUnique (frameSlot 0 0) h (f.relabel ren) atTape head knownHead
  have stampEq := valueUnique (frameSlot 2 0) stamp' (suc (label.relabel ren)) atTape rawStamp knownStamp
  have sourceRaw : D B Θ (eqn q' (labelOutput h t stamp' bs es)) := by
    simpa only [tape,q',ren,Matrix.cons_val_zero,Term.relabel_relabel,labelOutput] using eq
  have same := numberedCompare h t stamp' (f.relabel ren) (dom.relabel ren) (cod.relabel ren)
    (label.relabel ren) bs es headEq typeEq stampEq
  have source : D B Θ (eqn q' (labelOutput (f.relabel ren) (rawCons (dom.relabel ren) (cod.relabel ren))
      (suc (label.relabel ren)) bs es)) := by
    obtain ⟨a⟩ := sourceRaw
    obtain ⟨b⟩ := same
    exact ⟨trans a b⟩
  rw [formulaRelabelComposition]
  apply programCases fAbsShiftedExtras atTape (goal.relabel ren)
  intro δ t' Ξ shifted more step
  let all := t' ∘ ren
  have retain (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel all ∈ Ξ := by
    simpa only [all,formulaRelabelComposition] using more _ (scope φ mem)
  rw [formulaRelabelComposition]
  refine use δ all Ξ (bs.relabel t') (es.relabel t') shifted retain ?_ ?_ ?_ ?_ ?_
  · simpa only [eqnRelabel,fAbsLabelRename,rawConsRename,sucRelabel,q',all,Term.relabel_relabel] using renameInto source t' Ξ more
  · simpa only [q',w',r',all,Term.relabel_relabel] using graphMove (frameSlot 3 0) q' w' r' bs t' Ξ more base
  · simpa only [q',w',r',all,Term.relabel_relabel] using graphMove (frameSlot 4 0) q' w' r' es t' Ξ more extra
  · simpa only [atTape,tripleInputsRename,q',w',r',all,Term.relabel_relabel] using step
  · simpa only [sucRelabel] using graphMove fAbsSourceExtras q w r (suc old) all Ξ retain parsed

#print axioms exact_OpenFAbsSourceCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceCoordinatesProofV1
