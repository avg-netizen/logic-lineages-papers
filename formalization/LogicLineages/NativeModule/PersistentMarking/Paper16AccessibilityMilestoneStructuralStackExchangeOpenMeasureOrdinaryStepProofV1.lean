module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! An ordinary head exchange uses the permitted physical base permutation
or the smaller recursive argument exchange, exactly as in its source row. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureOrdinaryStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardOrdinary)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageKeep)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2 (exact_OpenUnaryConstructorMeasureEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2 (exact_PreviousStructuralMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2 (physicalMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withArgs (bagInvariant : OpenRawBagMeasureInvariant)
    (P : ExchangeImagePrograms) (F : Program 1) (h k a b l r ml mr : OTerm α)
    (src : TermMeasureFrame P F B Γ (ordinaryKey h a) (ordinaryKey k b) l r)
    (left : D B Γ (unary (physicalMeasure F false) ml a))
    (right : D B Γ (unary (physicalMeasure F false) mr b)) :
    D B Γ (eqn l r) := by
  let first := ordinaryKey h a
  let second := ordinaryKey k b
  let Root := programGraph P.head (suc z) ![h,k] ⊓
    (programGraph (comparedDeclaration P.declaration) (suc z) ![h,k] ⊓ programGraph rawExchangeBag (suc z) ![a,b])
  let Below := eqn h k ⊓ programGraph (imageExchange P false) (suc z) ![a,b]
  have smaller := exact_OpenSparsePairStrict B α Γ a b first second
    (exact_PackedRawFieldBound B α Γ (numeral 4) [h,a] a (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 4) [k,b] b (by simp))
  obtain ⟨sa⟩ := (exact_GuardOrdinary P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ h a).mp src.leftSyntax
  obtain ⟨sb⟩ := (exact_GuardOrdinary P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ k b).mp src.rightSyntax
  have build (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ) (equal : D B Δ (eqn ml mr)) :
      D B Δ (eqn l r) := by
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    exact exact_OpenUnaryConstructorMeasureEquality F false h k a b ml l r
      (m left) (exact_AlignPhysicalMeasure F false b ml mr equal (m right))
      (m src.leftMeasure) (m src.rightMeasure)
  have root : D B (Root :: Γ) (eqn l r) := by
    let Δ := Root :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have caseProof : Derivation B Δ Root := .hypothesis List.mem_cons_self
    exact build Δ keep (bagInvariant F B α Δ a b ml mr ⟨.conjunctionRight (.conjunctionRight caseProof)⟩
      (exchangeImageKeep Δ keep left) (exchangeImageKeep Δ keep right))
  have lower : D B (Below :: Γ) (eqn l r) := by
    let Δ := Below :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have caseProof : Derivation B Δ Below := .hypothesis List.mem_cons_self
    exact build Δ keep (exact_PreviousStructuralMeasure P F false (pairTerm first second) a b ml mr
      (m smaller) (m src.earlier) (m ⟨.conjunctionRight sa⟩) (m ⟨.conjunctionRight sb⟩)
      ⟨.conjunctionRight caseProof⟩ (m left) (m right))
  obtain ⟨parts⟩ := (exact_OpenExchangeTermParts P.head P.declaration rawExchangeBag
    4 2 B α Γ [h,a] [k,b] (by decide) rfl rfl).mp src.source
  obtain ⟨yes⟩ := root
  obtain ⟨next⟩ := lower
  exact ⟨disjunctionElimination parts (.implicationIntroduction yes) (.implicationIntroduction next)⟩

theorem exact_ExchangeOrdinaryMeasureStep (bagInvariant : OpenRawBagMeasureInvariant)
    (P : ExchangeImagePrograms) (F : Program 1) (h k a b l r : OTerm α)
    (src : TermMeasureFrame P F B Γ (ordinaryKey h a) (ordinaryKey k b) l r) :
    D B Γ (eqn l r) := by
  apply exact_PhysicalMeasurePair F false a b (eqn l r)
  intro β j Δ ml mr keep left right
  have here := termMeasureFrameRename j Δ keep src
  simp only [ordinaryRename] at here
  rw [eqnRelabel]
  exact withArgs bagInvariant P F (h.relabel j) (k.relabel j) (a.relabel j) (b.relabel j)
    (l.relabel j) (r.relabel j) ml mr here left right

#print axioms exact_ExchangeOrdinaryMeasureStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureOrdinaryStepProofV1
