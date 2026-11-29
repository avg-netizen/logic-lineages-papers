module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumOpenStepProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! All positive original term exchange branches on their actual pair table.
Frozen target SHA-256 `ebd4343c751d4c49fd0caed5be423cfb181ab247ab52c8d762adbf5f0f7c143b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqn eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget unaryAfter binaryAfter)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseOrderedMinimumOpenStepProof (disjRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBodyRename rawConsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1 (exact_PackedExchangePairCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksProofV1
  (exact_ExchangeFieldRuns exact_ExchangeFieldsBinaryReport exact_ExchangeRecursiveFieldReport)
open Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationProofV1 (exact_ExchangeDeclarationReport)
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1 (exact_OpenExchangeConjunctiveEither)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
  (exchangeMapDisjunction exchangeMapConjunction exchangeSelectorEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atPart (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (tag arity : Nat) (fs gs : List (OTerm α)) (prior old : OTerm α)
    (valid : (tag,arity) ∈ [(2,2),(4,2),(5,5),(6,4)])
    (len : fs.length = arity) (len' : gs.length = arity)
    (key : D B Γ (eqn (suc prior) (pairTerm (packedEndpoint tag fs) (packedEndpoint tag gs))))
    (table : G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z])
    (src : G B Γ rawSource (packedEndpoint tag fs) ![prior,old,z,z])
    (dst : G B Γ rawTarget (packedEndpoint tag gs) ![prior,old,z,z]) :
    G B Γ (exchangePartAt H Dec Bag tag tag) (suc z) ![prior,old,z,z] ↔
      D B Γ (exchangeTermAlternatives H Dec Bag tag fs gs) := by
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let x i := fs.getD i z
  let y i := gs.getD i z
  let equal i := eqn (x i) (y i)
  let value (P : Program 2) i := programGraph P (suc z) ![x i,y i]
  let relation terms i := value (exchangeProjection terms H Dec Bag) i
  let keepΓ (p : Formula α) (hp : p ∈ Γ) := hp
  have fields (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (i : Nat) (inRange : i < arity) :
      G B Δ (sourceField i) (x i) xs ∧ G B Δ (targetField i) (y i) xs :=
    exact_ExchangeFieldRuns tag tag i B α Δ xs fs gs (len.symm ▸ inRange) (len'.symm ▸ inRange)
      (src.map (Derivation.weakening keep)) (dst.map (Derivation.weakening keep))
  have eq (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (i : Nat) (inRange : i < arity) :
      G B Δ (equalField i) (suc z) xs ↔ D B Δ (equal i) :=
    let rows := fields Δ keep i inRange
    exchangeSelectorEquality (sourceField i) (targetField i) xs (x i) (y i) rows.1 rows.2
  have run (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (P : Program 2) (i : Nat) (inRange : i < arity) :
      G B Δ (binaryAfter P (sourceField i) (targetField i)) (suc z) xs ↔ D B Δ (value P i) :=
    let rows := fields Δ keep i inRange
    exact_ExchangeFieldsBinaryReport P i B α Δ xs (x i) (y i) (suc z) rows.1 rows.2
  have earlierField (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (terms : Bool) (i : Nat) (inRange : i < arity) :
      G B Δ (relatedField terms i) (suc z) xs ↔ D B Δ (relation terms i) :=
    let move {form : Formula α} (h : D B Γ form) := h.map (Derivation.weakening keep)
    exact_ExchangeRecursiveFieldReport terms H Dec Bag tag tag i B α Δ prior old (suc z) fs gs
      (move key) (move table) (move src) (move dst) (len.symm ▸ inRange) (len'.symm ▸ inRange)
  have declare (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (inRange : 0 < arity) :
      G B Δ (binaryAfter equalityTest (unaryAfter Dec (sourceField 0)) (unaryAfter Dec (targetField 0)))
        (suc z) xs ↔ D B Δ (value (comparedDeclaration Dec) 0) :=
    let rows := fields Δ keep 0 inRange
    exact_ExchangeDeclarationReport Dec B α Δ xs (x 0) (y 0) rows.1 rows.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at valid
  rcases valid with here | here | here | here
  · obtain ⟨rfl,rfl⟩ := here
    exact exchangeMapConjunction _ _ xs _ _ (eq Γ keepΓ 0 (by decide)) (earlierField Γ keepΓ true 1 (by decide))
  · obtain ⟨rfl,rfl⟩ := here
    let hp := binaryAfter H (sourceField 0) (targetField 0)
    let dp := binaryAfter equalityTest (unaryAfter Dec (sourceField 0)) (unaryAfter Dec (targetField 0))
    let bp := binaryAfter Bag (sourceField 1) (targetField 1)
    let go := conjunction (equalField 0) (relatedField false 1)
    change G B Γ (exchangeEither (conjunction hp (conjunction dp bp)) go) (suc z) xs ↔ _
    apply (exact_OpenExchangeConjunctiveEither hp (conjunction dp bp) go B α Γ xs).trans
    apply exchangeMapDisjunction
    · intro Δ keep
      exact exchangeMapConjunction hp (conjunction dp bp) xs _ _
        (run Δ keep H 0 (by decide))
        (exchangeMapConjunction dp bp xs _ _ (declare Δ keep (by decide)) (run Δ keep Bag 1 (by decide)))
    · intro Δ keep
      exact exchangeMapConjunction _ _ xs _ _ (eq Δ keep 0 (by decide)) (earlierField Δ keep false 1 (by decide))
  · obtain ⟨rfl,rfl⟩ := here
    let hp := binaryAfter H (sourceField 0) (targetField 0)
    let bp := binaryAfter Bag (sourceField 3) (targetField 3)
    let base := conjunction (relatedField false 3) (equalField 4)
    let extras := conjunction (equalField 3) (relatedField false 4)
    let sameHead := conjunction (equalField 0) (exchangeEither base extras)
    let either := exchangeEither (conjunction hp (conjunction bp (equalField 4))) sameHead
    change G B Γ (conjunction (equalField 1) (conjunction (equalField 2) either)) (suc z) xs ↔ _
    refine exchangeMapConjunction _ _ xs _ _ (eq Γ keepΓ 1 (by decide)) ?_
    refine exchangeMapConjunction _ _ xs _ _ (eq Γ keepΓ 2 (by decide)) ?_
    apply (exact_OpenExchangeConjunctiveEither hp (conjunction bp (equalField 4)) sameHead B α Γ xs).trans
    apply exchangeMapDisjunction
    · intro Δ keep
      exact exchangeMapConjunction hp _ xs _ _ (run Δ keep H 0 (by decide))
        (exchangeMapConjunction bp _ xs _ _ (run Δ keep Bag 3 (by decide)) (eq Δ keep 4 (by decide)))
    · intro Δ keep
      refine exchangeMapConjunction _ _ xs _ _ (eq Δ keep 0 (by decide)) ?_
      apply (exact_OpenExchangeConjunctiveEither (relatedField false 3) (equalField 4) extras B α Δ xs).trans
      apply exchangeMapDisjunction
      · intro Ω stay
        have both (p : Formula α) (h : p ∈ Γ) := stay p (keep p h)
        exact exchangeMapConjunction _ _ xs _ _ (earlierField Ω both false 3 (by decide)) (eq Ω both 4 (by decide))
      · intro Ω stay
        have both (p : Formula α) (h : p ∈ Γ) := stay p (keep p h)
        exact exchangeMapConjunction _ _ xs _ _ (eq Ω both 3 (by decide)) (earlierField Ω both false 4 (by decide))
  · obtain ⟨rfl,rfl⟩ := here
    let onFn := conjunction (relatedField true 2) (equalField 3)
    let onArg := conjunction (equalField 2) (relatedField true 3)
    change G B Γ (conjunction (equalField 0) (conjunction (equalField 1) (exchangeEither onFn onArg))) (suc z) xs ↔ _
    refine exchangeMapConjunction _ _ xs _ _ (eq Γ keepΓ 0 (by decide)) ?_
    refine exchangeMapConjunction _ _ xs _ _ (eq Γ keepΓ 1 (by decide)) ?_
    apply (exact_OpenExchangeConjunctiveEither (relatedField true 2) (equalField 3) onArg B α Γ xs).trans
    apply exchangeMapDisjunction
    · intro Δ keep
      exact exchangeMapConjunction _ _ xs _ _ (earlierField Δ keep true 2 (by decide)) (eq Δ keep 3 (by decide))
    · intro Δ keep
      exact exchangeMapConjunction _ _ xs _ _ (eq Δ keep 2 (by decide)) (earlierField Δ keep true 3 (by decide))

private theorem endpointRename {β : Type} (tag : Nat) (fs : List (OTerm α)) (j : α → β) :
    (packedEndpoint tag fs).relabel j = packedEndpoint tag (fs.map (fun u => u.relabel j)) := by
  simp only [packedEndpoint,rawConsRename,packedBodyRename,numeralRename]

private theorem indexRename {β : Type} (fs : List (OTerm α)) (i : Nat) (j : α → β) :
    (fs.getD i z).relabel j = (fs.map (fun u => u.relabel j)).getD i z := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases fs[i]? <;> simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,zRelabel]

private theorem alternativesRename {β : Type} (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (tag arity : Nat) (fs gs : List (OTerm α)) (j : α → β)
    (valid : (tag,arity) ∈ [(2,2),(4,2),(5,5),(6,4)]) :
    (exchangeTermAlternatives H Dec Bag tag fs gs).relabel j =
      exchangeTermAlternatives H Dec Bag tag (fs.map (fun u => u.relabel j)) (gs.map (fun u => u.relabel j)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at valid
  rcases valid with h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals simp only [exchangeTermAlternatives,disjRename,conjunctionRename,programRename,
    binaryInputsRename,sucRelabel,zRelabel,eqnRelabel,indexRename]

theorem exact_OpenExchangeTermParts : OpenExchangeTermParts := by
  intro H Dec Bag tag arity B α Γ fs gs valid len len'
  let old := programGraph (exchangeProjection true H Dec Bag) (suc z) ![packedEndpoint tag fs,packedEndpoint tag gs]
  let facts := exchangeTermAlternatives H Dec Bag tag fs gs
  have work (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        (D B Δ (old.relabel j) ↔ D B Δ (facts.relabel j)) → D B Δ (goal.relabel j)) : D B Γ goal := by
    apply exact_PackedExchangePairCases H Dec Bag tag tag B α Γ fs gs (suc z) goal
    intro β j Δ prior prev keep key table source dest stage
    simp only [sucRelabel,zRelabel,endpointRename] at stage
    simp only [endpointRename] at key source dest
    let fs' := fs.map (fun u => u.relabel j)
    let gs' := gs.map (fun u => u.relabel j)
    have shapeF : fs'.length = arity := by
      change (fs.map (fun u => u.relabel j)).length = arity
      rw [List.length_map]
      exact len
    have shapeG : gs'.length = arity := by
      change (gs.map (fun u => u.relabel j)).length = arity
      rw [List.length_map]
      exact len'
    have mapped := atPart (B := B) (Γ := Δ) H Dec Bag tag arity fs' gs'
      prior prev valid shapeF shapeG key table source dest
    have oldTape : old.relabel j =
        programGraph (exchangeProjection true H Dec Bag) (suc z) ![packedEndpoint tag fs',packedEndpoint tag gs'] := by
      simp only [old,programRename,binaryInputsRename,sucRelabel,zRelabel,endpointRename,fs',gs']
    have factTape : facts.relabel j = exchangeTermAlternatives H Dec Bag tag fs' gs' :=
      alternativesRename H Dec Bag tag arity fs gs j valid
    apply use β j Δ keep
    rw [oldTape,factTape]
    exact stage.symm.trans mapped
  constructor
  · intro held
    exact work facts (fun β j Δ keep link => link.mp (renameInto held j Δ keep))
  · intro held
    exact work old (fun β j Δ keep link => link.mpr (renameInto held j Δ keep))

#print axioms exact_OpenExchangeTermParts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
