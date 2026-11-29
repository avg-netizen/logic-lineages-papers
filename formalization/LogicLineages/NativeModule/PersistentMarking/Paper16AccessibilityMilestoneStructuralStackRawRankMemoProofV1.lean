module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchMemoThinLookupChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestSubtractionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Use the original scratch table at the exact predecessor and subtraction lag.
Frozen target SHA-256 `6c823b45b45a1383a47561b305b19ddd1ef7f4e78c6aad567ac5838481cc33b1`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique outputTransport headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalEqualityTestSubtractionProof (actualOriginalSubtractionDiagonal)
open ID1Completion.InternalEqualityTestSubtractionSupportProof (subTransport)
open ID1Completion.InternalListCodec (consCode headCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consDestruction)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalRawListRecursion (lookup)
open ID1Completion.InternalRawListRecursionSyntaxProof (lookupGraph lookupRename)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn zRelabel sucRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc addSucc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable scratchBase scratchStep)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof
  (binaryInputsRename tripleInputsRename quadInputsRename)
open NumberedWindowInternalScratchMemoThinLookupChecks (tableLookup)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (binaryGraph)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (priorRawRow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rowIntroduction (Base : Program 2) (R : Program 4) (prior old value : OTerm α)
    (table : G B Γ (scratchTable Base R) old ![prior,z,z])
    (update : G B Γ R value ![prior,old,z,z]) :
    G B Γ (scratchRow Base R) value ![suc prior,z,z] := by
  let goal := programGraph (scratchRow Base R) value ![suc prior,z,z]
  change Nonempty (Derivation B Γ goal)
  apply programCases consCode ![value,old] goal
  intro β j Δ next keep cell
  simp only [binaryInputsRename] at cell
  have known := renameInto table j Δ keep
  have step := renameInto update j Δ keep
  simp only [programRename,tripleInputsRename,zRelabel] at known
  simp only [programRename,quadInputsRename,zRelabel] at step
  let k := prior.relabel j
  let t := old.relabel j
  let v := value.relabel j
  let tape : Fin 4 → OTerm β := ![k,t,z,z]
  have actual : G B Δ (scratchStep R) next tape := by
    apply compositionValue consCode ![R,.projection 1] next tape ![v,t] cell
    exact fun i => Fin.cases step (Fin.cases (projectionValue 1 tape) (fun q => Fin.elim0 q)) i
  have newTable : G B Δ (scratchTable Base R) next ![suc k,z,z] := by
    unfold G programGraph at actual ⊢
    unfold programGraph at known
    exact recursionSuccessorIntroduction Δ (OrdinaryArithmetic.graphFormula (scratchBase Base))
      (OrdinaryArithmetic.graphFormula (scratchStep R)) next k t ![z,z] known actual
  obtain ⟨fields⟩ := consDestruction next v t cell
  simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
  apply compositionValue headCode (fun _ : Fin 1 => scratchTable Base R)
    v ![suc k,z,z] ![next] ⟨Derivation.conjunctionLeft fields⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact newTable

theorem exact_RawRankStep : RawRankStep := by
  intro Base R B α Γ prior old value table
  constructor
  · exact rowIntroduction Base R prior old value table
  · intro report
    apply programCases R ![prior,old,z,z] _
    intro β j Δ calculated keep stage
    simp only [quadInputsRename,zRelabel] at stage
    simp only [programRename,quadInputsRename,zRelabel]
    have saved := renameInto table j Δ keep
    have observed := renameInto report j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at saved observed
    let k := prior.relabel j
    let t := old.relabel j
    let v := value.relabel j
    have expected := rowIntroduction Base R k t calculated saved stage
    have same := valueUnique (scratchRow Base R) calculated v ![suc k,z,z] expected observed
    exact outputTransport R calculated v ![k,t,z,z] same stage

private theorem rankLookupAtLag (Base : Program 2) (R childProgram : Program 4)
    (prior old child value lag : OTerm α)
    (table : G B Γ (scratchTable Base R) old ![prior,z,z])
    (offset : Nonempty (Derivation B Γ (eqn (OrdinaryArithmetic.addTerm child lag) prior)))
    (read : G B Γ childProgram child ![prior,old,z,z]) :
    (G B Γ (priorRawRow childProgram) value ![prior,old,z,z] ↔
      G B Γ (scratchRow Base R) value ![child,z,z]) := by
  let add := OrdinaryArithmetic.addTerm child lag
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let delay := binaryAfter subtract childProgram (.projection 0)
  let inputs : Fin 2 → Program 4 := ![delay,.projection 1]
  have computed := (actualOriginalSubtractionDiagonal B α child lag).map (fun d => weakenClosed d Γ)
  have difference := subTransport lag child add child prior ⟨refl _⟩ offset computed
  have shown : G B Γ delay lag xs :=
    binaryGraph subtract childProgram (.projection 0) lag child prior xs difference read (projectionValue 0 xs)
  have tapes : ∀ i, G B Γ (inputs i) ((![lag,old] : Fin 2 → OTerm α) i) xs :=
    fun i => Fin.cases shown (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i
  have atLag : G B Γ (scratchTable Base R) old ![add,z,z] :=
    headTransport (scratchTable Base R) old prior add ![z,z] (offset.map symm) table
  constructor
  · intro held
    have result : Nonempty (Derivation B Γ (lookupGraph value lag old)) :=
      compositionRecover lookup inputs value xs ![lag,old] held tapes
    apply programCases (scratchRow Base R) ![child,z,z] _
    intro β j Δ row keep candidate
    simp only [programRename,tripleInputsRename,zRelabel]
    simp only [tripleInputsRename,zRelabel] at candidate
    have saved := renameInto atLag j Δ keep
    have wanted := renameInto result j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel,add,addRelabel] at saved
    rw [lookupRename] at wanted
    let c := child.relabel j
    let l := lag.relabel j
    let t := old.relabel j
    let v := value.relabel j
    have expected := tableLookup Base R row c l t ![z,z] candidate saved
    have same := valueUnique lookup row v ![l,t] expected wanted
    exact outputTransport (scratchRow Base R) row v ![c,z,z] same candidate
  · intro held
    exact compositionValue lookup inputs value xs ![lag,old]
      (tableLookup Base R value child lag old ![z,z] held atLag) tapes

theorem exact_RawRankLookup : RawRankLookup := by
  intro Base R childProgram B α Γ prior old child value table earlier read
  let left := programGraph (priorRawRow childProgram) value ![prior,old,z,z]
  let right := programGraph (scratchRow Base R) value ![child,z,z]
  have useOffset (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        (Nonempty (Derivation B Δ (left.relabel j)) ↔
          Nonempty (Derivation B Δ (right.relabel j))) →
        Nonempty (Derivation B Δ (goal.relabel j))) :
      Nonempty (Derivation B Γ goal) := by
    apply orderCases Γ child (suc prior) goal earlier
    intro β j Δ lag keep order
    simp only [sucRelabel] at order
    have shift := order.map (fun v => cancelSuc
      (trans (symm (addSucc (child.relabel j) lag)) v))
    have tab := renameInto table j Δ keep
    have rd := renameInto read j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at tab
    simp only [programRename,quadInputsRename,zRelabel] at rd
    have rows := rankLookupAtLag Base R childProgram (prior.relabel j) (old.relabel j)
      (child.relabel j) (value.relabel j) lag tab shift rd
    exact use β j Δ keep (by
      simpa only [left,right,programRename,quadInputsRename,tripleInputsRename,zRelabel] using rows)
  exact ⟨fun held => useOffset right (fun β j Δ keep eq => eq.mp (renameInto held j Δ keep)),
    fun held => useOffset left (fun β j Δ keep eq => eq.mpr (renameInto held j Δ keep))⟩

#print axioms exact_RawRankStep
#print axioms exact_RawRankLookup

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
