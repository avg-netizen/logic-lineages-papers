module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! The two projections expose the same installed row on either tape.
Frozen target SHA-256 `a95726bcb8efaa9a781f21e534e9449f0a9db33ea0819344f02a31ac29005956`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (priorRawRow)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankLookup)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_RawRankSelectedRow : RawRankSelectedRow := by
  intro Base R B α Γ raw row
  let f : Fin 3 → Program 1 := ![.projection 0,constantZero 1,constantZero 1]
  let vals : Fin 3 → OTerm α := ![raw,z,z]
  have args : ∀ i, G B Γ (f i) (vals i) ![raw] :=
    fun i => Fin.cases (projectionValue 0 ![raw])
      (Fin.cases (constantZeroValue ![raw]) (Fin.cases (constantZeroValue ![raw]) (fun q => Fin.elim0 q))) i
  exact ⟨fun held => compositionRecover (scratchRow Base R) f row ![raw] vals held args,
    fun held => compositionValue (scratchRow Base R) f row ![raw] vals held args⟩

theorem exact_RawRankColumnLookup : RawRankColumnLookup := by
  intro Base R childProgram column B α Γ prior old child value table earlier read
  let inner := priorRawRow childProgram
  let select := selectedRawRow Base R
  let tape : Fin 4 → OTerm α := ![prior,old,z,z]
  let L := programGraph (unaryAfter column inner) value tape
  let T := programGraph (applyUnary column select) value ![child]
  have both (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (row : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        G B Δ select row ![child.relabel j] →
        G B Δ inner row ![prior.relabel j,old.relabel j,z,z] →
        Nonempty (Derivation B Δ (goal.relabel j))) :
      Nonempty (Derivation B Γ goal) := by
    apply programCases select ![child] goal
    intro β j Δ row keep chosen
    simp only [oneRename] at chosen
    have tab := renameInto table j Δ keep
    have bound := renameInto earlier j Δ keep
    have picked := renameInto read j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at tab
    simp only [orderRename,sucRelabel] at bound
    simp only [programRename,quadInputsRename,zRelabel] at picked
    have ran := (exact_RawRankSelectedRow Base R B β Δ (child.relabel j) row).mp chosen
    have found := (exact_RawRankLookup Base R childProgram B β Δ (prior.relabel j)
      (old.relabel j) (child.relabel j) row tab bound picked).mpr ran
    exact use β j Δ row keep chosen found
  constructor
  · intro held
    apply both T
    intro β j Δ row keep chosen found
    have original := renameInto held j Δ keep
    simp only [programRename,quadInputsRename,zRelabel] at original
    simp only [T,programRename,oneRename]
    let xs : Fin 4 → OTerm β := ![prior.relabel j,old.relabel j,z,z]
    have projected : G B Δ column (value.relabel j) ![row] := by
      apply compositionRecover column (fun _ : Fin 1 => inner) (value.relabel j) xs ![row] original
      intro i
      obtain rfl := Fin.eq_zero i
      exact found
    exact makeUnary column select (value.relabel j) (child.relabel j) row projected chosen
  · intro held
    apply both L
    intro β j Δ row keep chosen found
    have original := renameInto held j Δ keep
    simp only [programRename,oneRename] at original
    simp only [L,tape,programRename,quadInputsRename,zRelabel]
    have projected : G B Δ column (value.relabel j) ![row] := by
      apply compositionRecover column (fun _ : Fin 1 => select) (value.relabel j) ![child.relabel j]
        ![row] original
      intro i
      obtain rfl := Fin.eq_zero i
      exact chosen
    exact unaryGraph column inner (value.relabel j) row ![prior.relabel j,old.relabel j,z,z] projected found

#print axioms exact_RawRankSelectedRow
#print axioms exact_RawRankColumnLookup

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
