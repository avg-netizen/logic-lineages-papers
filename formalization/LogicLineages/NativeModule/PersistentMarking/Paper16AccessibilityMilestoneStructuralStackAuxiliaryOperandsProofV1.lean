module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileSelfProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Same selected application, same original operand minima.
Frozen target SHA-256 `3f489d730c6acca51801f39b873f242d47cdd709a6ceac6839739df4270ee05f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastReport)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAuxProfileLeastProof (auxProfileLeast)
open NumberedWindowInternalLiteralAuxProfileLeastOpenProof (exact_OpenLiteralAuxProfileLeastReport)
open NumberedWindowInternalLiteralAuxProfileSelfProof (exact_OpenLiteralAuxProfileSelfLeast)
open NumberedWindowInternalLiteralGuardedSelfLeastProof (exact_OpenLiteralGuardedSelfLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
  (fullAuxiliaryDecorator childGuardedLeast exact_FullAuxiliaryDecoratorOpen)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassProofV1 (exact_FilteredAuxiliaryLeastCases)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private abbrev F (p : Formula α) := Nonempty (Derivation B Γ p)

private theorem consEqual (h h' t t' : OTerm α)
    (a : F (B := B) (Γ := Γ) (eqn h h')) (b : F (B := B) (Γ := Γ) (eqn t t')) :
    F (B := B) (Γ := Γ) (eqn (rawCons h t) (rawCons h' t')) := by
  have moved := inputsTransport fieldCons (rawCons h t) ![h,t] ![h',t']
    (fun i => Fin.cases a (Fin.cases b (fun j => Fin.elim0 j)) i) (consGraph h t)
  exact valueUnique fieldCons (rawCons h t) (rawCons h' t') ![h',t'] moved (consGraph h' t')

private theorem retapeAux (d d' c c' f a : OTerm α)
    (dom : F (B := B) (Γ := Γ) (eqn d d')) (cod : F (B := B) (Γ := Γ) (eqn c c')) :
    F (B := B) (Γ := Γ) (eqn (auxiliaryTerm d c f a) (auxiliaryTerm d' c' f a)) := by
  let tail := rawCons f (rawCons a z)
  have last := consEqual c c' tail tail cod ⟨refl _⟩
  have list := consEqual d d' _ _ dom last
  exact consEqual (numeral 6) (numeral 6) _ _ ⟨refl _⟩ list

private theorem originalLeast (L : Program 3) (ctx ty q value : OTerm α)
    (held : G B Γ (guardedLeast (headerLeast (fullAuxiliaryDecorator L))) (suc value) ![ctx,ty,q]) :
    G B Γ L (suc value) ![ctx,ty,q] := by
  obtain ⟨outer⟩ := exact_OpenAtomicLeastReport (headerLeast (fullAuxiliaryDecorator L)) ctx ty q value held
  obtain ⟨one⟩ := exact_OpenLiteralHeaderLeastReport (fullAuxiliaryDecorator L) ctx ty q value ⟨.conjunctionLeft outer⟩
  exact exact_FullAuxiliaryDecoratorOpen.erase L B α Γ ctx ty q value ⟨.conjunctionLeft one⟩

private theorem childFromSelf (L : Program 3) (ctx ty q : OTerm α)
    (held : G B Γ L (suc q) ![ctx,ty,q]) :
    G B Γ (childGuardedLeast L) (suc q) ![ctx,ty,q] :=
  exact_OpenLiteralGuardedSelfLeast (auxProfileLeast L) ctx ty q (exact_OpenLiteralAuxProfileSelfLeast L ctx ty q held)

private theorem childToOriginal (L : Program 3) (ctx ty q value : OTerm α)
    (held : G B Γ (childGuardedLeast L) (suc value) ![ctx,ty,q]) :
    G B Γ L (suc value) ![ctx,ty,q] := by
  obtain ⟨atoms⟩ := exact_OpenAtomicLeastReport (headerLeast (auxProfileLeast L)) ctx ty q value held
  obtain ⟨header⟩ := exact_OpenLiteralHeaderLeastReport (auxProfileLeast L) ctx ty q value ⟨.conjunctionLeft atoms⟩
  obtain ⟨profile⟩ := exact_OpenLiteralAuxProfileLeastReport L ctx ty q value ⟨.conjunctionLeft header⟩
  exact ⟨.conjunctionLeft profile⟩

theorem exact_FilteredAuxiliaryOperands : FilteredAuxiliaryOperands := by
  intro L B α Γ ctx dom cod fn arg selected goal actual fnSelf argSelf parent use
  apply exact_FilteredAuxiliaryLeastCases L B α Γ ctx dom cod fn arg selected goal parent
  intro β j Δ d c f a keep shell domEq codEq fnClass argClass
  let src := ctx.relabel j
  let domain := dom.relabel j
  let result := cod.relabel j
  let x := fn.relabel j
  let u := arg.relabel j
  have fCall := renameInto fnSelf j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename,sucRelabel] at fCall
  have aCall := renameInto argSelf j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at aCall
  let arrow := rawCons domain result
  have headMin := originalLeast L src arrow x x fCall
  have argMin := originalLeast L src domain u u aCall
  have tokenF := (fnClass (suc x)).mp (childFromSelf L src arrow x headMin)
  have tokenA := (argClass (suc u)).mp (childFromSelf L src domain u argMin)
  have changeArrow := consEqual domain d result c domEq codEq
  have movedF := inputsTransport L (suc x) ![src,rawCons d c,f] ![src,arrow,f]
    (fun i => Fin.cases ⟨refl src⟩ (Fin.cases (changeArrow.map symm)
      (Fin.cases ⟨refl f⟩ (fun j => Fin.elim0 j))) i)
    (childToOriginal L src (rawCons d c) f x tokenF)
  have movedA := inputsTransport L (suc u) ![src,d,a] ![src,domain,a]
    (fun i => Fin.cases ⟨refl src⟩ (Fin.cases (domEq.map symm)
      (Fin.cases ⟨refl a⟩ (fun j => Fin.elim0 j))) i)
    (childToOriginal L src d a u tokenA)
  obtain ⟨termEq⟩ := shell
  obtain ⟨reshaped⟩ := retapeAux domain d result c f a domEq codEq
  exact use β j Δ f a keep ⟨trans termEq (symm reshaped)⟩ headMin movedF argMin movedA

#print axioms exact_FilteredAuxiliaryOperands

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsProofV1
