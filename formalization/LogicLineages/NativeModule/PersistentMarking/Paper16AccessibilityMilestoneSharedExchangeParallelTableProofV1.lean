module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Frozen target SHA-256 `77a4097da284c296c35367471bd6e7d6115ecb5852735fec1e2a0f9dd4662fe0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelTableProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (keyReports binaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter unaryAfter goodKey)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1
  (exact_OpenParallelLeaf positiveBranch exact_ParallelRelationCases)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1 (exchangeMapDisjunction)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (exchangeTermRoute)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
  (exact_RawRankColumnLookup exact_RawRankSelectedRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weaken {p : Formula α} (h : D B Γ p) (Δ : List (Formula α))
    (keep : ∀ f ∈ Γ, f ∈ Δ) : D B Δ p :=
  h.map (Derivation.weakening keep)

private theorem binaryReports (R : Program 2) (p q : Program 4) (a b out : OTerm α) (xs : Fin 4 → OTerm α)
    (left : G B Γ p a xs) (right : G B Γ q b xs) :
    G B Γ (binaryAfter R p q) out xs ↔ G B Γ R out ![a,b] := by
  constructor
  · intro held
    apply compositionRecover R (Fin.cons p (Fin.cons q Fin.elim0)) out xs ![a,b] held
    intro i
    exact Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i
  · intro held
    exact binaryGraph R p q out a b xs held left right

private theorem lookupAtPair (X : Program 2) (flag : Bool) (a b out : OTerm α) :
    G B Γ (parallelLookup X flag) out ![a,b] ↔
      G B Γ (applyUnary (if flag then cellHead else cellTail) (selectedRawRow (constantOne 2) (parallelStage X)))
        out ![pairTerm a b] := by
  let P := applyUnary (if flag then cellHead else cellTail) (selectedRawRow (constantOne 2) (parallelStage X))
  have chosen (j : Fin 1) : G B Γ pair ((![pairTerm a b] : Fin 1 → OTerm α) j) ![a,b] := by
    obtain rfl := Fin.eq_zero j
    exact pairGraph a b
  exact ⟨fun h => compositionRecover P (fun _ : Fin 1 => pair) out ![a,b] ![pairTerm a b] h chosen,
    fun h => compositionValue P (fun _ : Fin 1 => pair) out ![a,b] ![pairTerm a b] h chosen⟩

theorem exact_OpenParallelChildLookup : OpenParallelChildLookup := by
  intro X flag p q B α Γ a b prior old table less left right
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let leaf := binaryAfter (parallelLeaf X flag) p q
  let recurse := unaryAfter (if flag then cellHead else cellTail)
    (Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2.relatedRow p q)
  have testZero (Δ : List (Formula α)) (keep : ∀ f ∈ Γ, f ∈ Δ)
      (absent : D B Δ (programGraph leaf (suc z) xs).not) : G B Δ leaf z xs := by
    let t := programGraph (parallelLeaf X flag) (suc z) ![a,b]
    have no : D B Δ t.not := by
      obtain ⟨bad⟩ := weaken absent (t :: Δ) (fun _ mem => List.mem_cons_of_mem _ mem)
      have selected := binaryReports (parallelLeaf X flag) p q a b (suc z) xs
        (weaken left (t :: Δ) (fun f mem => List.mem_cons_of_mem _ (keep f mem)))
        (weaken right (t :: Δ) (fun f mem => List.mem_cons_of_mem _ (keep f mem)))
      obtain ⟨good⟩ := selected.mpr ⟨.hypothesis List.mem_cons_self⟩
      exact ⟨.implicationIntroduction (.implicationElimination bad good)⟩
    exact (binaryReports (parallelLeaf X flag) p q a b z xs (weaken left Δ keep) (weaken right Δ keep)).mpr
      ((exact_OpenParallelLeaf X flag B α Δ a b).2.2 no)
  apply (positiveBranch leaf recurse xs testZero).trans
  apply Iff.trans _ (exact_ParallelRelationCases X flag a b).symm
  apply exchangeMapDisjunction
  · intro Δ keep
    exact binaryReports (parallelLeaf X flag) p q a b (suc z) xs (weaken left Δ keep) (weaken right Δ keep)
  · intro Δ keep
    have key := binaryGraph pair p q (pairTerm a b) a b xs (pairGraph a b) (weaken left Δ keep) (weaken right Δ keep)
    have fact := exact_RawRankColumnLookup (constantOne 2) (parallelStage X) (binaryAfter pair p q)
      (if flag then cellHead else cellTail) B α Δ prior old (pairTerm a b) (suc z)
      (weaken table Δ keep) (weaken less Δ keep) key
    exact fact.trans (lookupAtPair X flag a b (suc z)).symm

private theorem columnGraph (X : Program 2) (flag : Bool) (a b prior old t l : OTerm α)
    (key : D B Γ (eqn (suc prior) (pairTerm a b)))
    (table : G B Γ (scratchTable (constantOne 2) (parallelStage X)) old ![prior,z,z])
    (term : G B Γ (exchangeTermRoute (parallelTermRoutes X)) t ![prior,old,z,z])
    (args : G B Γ (parallelArguments X) l ![prior,old,z,z]) :
    G B Γ (parallelLookup X flag) (if flag then t else l) ![a,b] := by
  let base := constantOne 2
  let R := parallelStage X
  let p := scratchRow base R
  let row := rawCons t l
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  have reports := keyReports prior old a b key
  have combined := consOfGraph (exchangeTermRoute (parallelTermRoutes X)) (parallelArguments X) t l xs term args
  have stage : G B Γ R row xs :=
    successorBranchIntro goodKey (constantZero 4) _ row z xs reports.valid combined
  have atSucc := (exact_RawRankStep base R B α Γ prior old row table).mp stage
  have moved : G B Γ p row ![pairTerm a b,z,z] :=
    inputsTransport p row ![suc prior,z,z] ![pairTerm a b,z,z]
      (fun j => Fin.cases key (Fin.cases ⟨refl z⟩ (Fin.cases ⟨refl z⟩ (fun k => Fin.elim0 k))) j) atSucc
  have selected := (exact_RawRankSelectedRow base R B α Γ (pairTerm a b) row).mpr moved
  obtain ⟨pairing⟩ := canonicalCell (body := B) (Γ := Γ) t l
  apply (lookupAtPair X flag a b (if flag then t else l)).mpr
  cases flag
  · exact makeUnary cellTail (selectedRawRow base R) l (pairTerm a b) row
      ⟨.conjunctionRight (.conjunctionRight pairing)⟩ selected
  · exact makeUnary cellHead (selectedRawRow base R) t (pairTerm a b) row
      ⟨.conjunctionLeft (.conjunctionRight pairing)⟩ selected

private theorem withColumns (X : Program 2) (prior old : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (t l : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      G B Δ (exchangeTermRoute (parallelTermRoutes X)) t ![prior.relabel j,old.relabel j,z,z] →
      G B Δ (parallelArguments X) l ![prior.relabel j,old.relabel j,z,z] →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases (exchangeTermRoute (parallelTermRoutes X)) ![prior,old,z,z] goal
  intro β j Δ t keep term
  simp only [quadInputsRename,zRelabel] at term
  apply programCases (parallelArguments X) ![prior.relabel j,old.relabel j,z,z] (goal.relabel j)
  intro γ k Θ l stay args
  have priorTerm := renameInto term k Θ stay
  simp only [programRename,quadInputsRename,zRelabel,Term.relabel_relabel] at priorTerm
  simp only [quadInputsRename,zRelabel,Term.relabel_relabel] at args
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Θ (t.relabel k) l (keepsComp Γ Δ Θ j k keep stay) priorTerm args

theorem exact_OpenParallelRelationColumn : OpenParallelRelationColumn := by
  intro X flag B α Γ a b prior old key table
  let step := if flag then exchangeTermRoute (parallelTermRoutes X) else parallelArguments X
  let front := parallelLookup X flag
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  have both (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u : OTerm β),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        G B Δ front u ![a.relabel j,b.relabel j] →
        G B Δ step u ![prior.relabel j,old.relabel j,z,z] → D B Δ (goal.relabel j)) :
      D B Γ goal := by
    apply withColumns X prior old goal
    intro β j Δ t l keep term args
    have current := renameInto key j Δ keep
    simp only [eqnRelabel,sucRelabel,typedPairRename] at current
    have scratch := renameInto table j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at scratch
    have expose := columnGraph X flag (a.relabel j) (b.relabel j) (prior.relabel j) (old.relabel j)
      t l current scratch term args
    apply use β j Δ (if flag then t else l) keep expose
    cases flag
    · exact args
    · exact term
  constructor
  · intro held
    apply both (programGraph step (suc z) xs)
    intro β j Δ u keep frontRun stepRun
    have value := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at value
    simp only [programRename,quadInputsRename,sucRelabel,zRelabel,xs]
    exact outputTransport step u (suc z) ![prior.relabel j,old.relabel j,z,z]
      (valueUnique front u (suc z) ![a.relabel j,b.relabel j] frontRun value) stepRun
  · intro held
    apply both (programGraph front (suc z) ![a,b])
    intro β j Δ u keep frontRun stepRun
    have value := renameInto held j Δ keep
    simp only [programRename,quadInputsRename,sucRelabel,zRelabel,xs] at value
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact outputTransport front u (suc z) ![a.relabel j,b.relabel j]
      (valueUnique step u (suc z) ![prior.relabel j,old.relabel j,z,z] stepRun value) frontRun

#print axioms exact_OpenParallelChildLookup
#print axioms exact_OpenParallelRelationColumn

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelTableProofV1
