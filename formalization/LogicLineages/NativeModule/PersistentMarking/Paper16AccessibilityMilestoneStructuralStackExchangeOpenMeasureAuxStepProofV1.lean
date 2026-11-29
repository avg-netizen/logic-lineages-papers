module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The original tag-six branches change one smaller operand, while the
other keeps precisely the same raw code. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureAuxStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2 (exact_OpenBinaryConstructorMeasureEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2 (exact_PreviousStructuralMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2 (physicalMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withChildren (P : ExchangeImagePrograms) (F : Program 1)
    (dom dom' cod cod' f f' a a' fl fr al ar l r : OTerm α)
    (src : TermMeasureFrame P F B Γ (auxiliaryTerm dom cod f a) (auxiliaryTerm dom' cod' f' a') l r)
    (mf : D B Γ (unary (physicalMeasure F true) fl f))
    (mf' : D B Γ (unary (physicalMeasure F true) fr f'))
    (ma : D B Γ (unary (physicalMeasure F true) al a))
    (ma' : D B Γ (unary (physicalMeasure F true) ar a')) : D B Γ (eqn l r) := by
  let q := auxiliaryTerm dom cod f a
  let t := auxiliaryTerm dom' cod' f' a'
  let key := pairTerm q t
  let MoveF := programGraph (imageExchange P true) (suc z) ![f,f'] ⊓ eqn a a'
  let MoveA := eqn f f' ⊓ programGraph (imageExchange P true) (suc z) ![a,a']
  have lowF := exact_OpenSparsePairStrict B α Γ f f' q t
    (exact_PackedRawFieldBound B α Γ (numeral 6) [dom,cod,f,a] f (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 6) [dom',cod',f',a'] f' (by simp))
  have lowA := exact_OpenSparsePairStrict B α Γ a a' q t
    (exact_PackedRawFieldBound B α Γ (numeral 6) [dom,cod,f,a] a (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 6) [dom',cod',f',a'] a' (by simp))
  obtain ⟨left⟩ := (exact_GuardApplication P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ dom cod f a).mp src.leftSyntax
  obtain ⟨right⟩ := (exact_GuardApplication P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ dom' cod' f' a').mp src.rightSyntax
  let fs : D B Γ (unary (imageSyntax P true) (suc z) f) := ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight left))⟩
  let fs' : D B Γ (unary (imageSyntax P true) (suc z) f') := ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight right))⟩
  let argSyntax : D B Γ (unary (imageSyntax P true) (suc z) a) := ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight left))⟩
  let argSyntax' : D B Γ (unary (imageSyntax P true) (suc z) a') := ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight right))⟩
  have build (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ)
      (ef : D B Δ (eqn fl fr)) (ea : D B Δ (eqn al ar)) : D B Δ (eqn l r) := by
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    exact exact_OpenBinaryConstructorMeasureEquality F true dom dom' cod cod' f f' a a' fl al l r
      (m mf) (exact_AlignPhysicalMeasure F true f' fl fr ef (m mf'))
      (m ma) (exact_AlignPhysicalMeasure F true a' al ar ea (m ma')) (m src.leftMeasure) (m src.rightMeasure)
  have fromFunction : D B (MoveF :: Γ) (eqn l r) := by
    let Δ := MoveF :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have known : Derivation B Δ MoveF := .hypothesis List.mem_cons_self
    apply build Δ keep
    · exact exact_PreviousStructuralMeasure P F true key f f' fl fr
        (m lowF) (m src.earlier) (m fs) (m fs') ⟨.conjunctionLeft known⟩ (m mf) (m mf')
    · exact exact_EqualPhysicalMeasure F true a a' al ar ⟨.conjunctionRight known⟩ (m ma) (m ma')
  have fromArgument : D B (MoveA :: Γ) (eqn l r) := by
    let Δ := MoveA :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have known : Derivation B Δ MoveA := .hypothesis List.mem_cons_self
    apply build Δ keep
    · exact exact_EqualPhysicalMeasure F true f f' fl fr ⟨.conjunctionLeft known⟩ (m mf) (m mf')
    · exact exact_PreviousStructuralMeasure P F true key a a' al ar
        (m lowA) (m src.earlier) (m argSyntax) (m argSyntax') ⟨.conjunctionRight known⟩ (m ma) (m ma')
  obtain ⟨parts⟩ := (exact_OpenExchangeTermParts P.head P.declaration rawExchangeBag
    6 4 B α Γ [dom,cod,f,a] [dom',cod',f',a'] (by decide) rfl rfl).mp src.source
  obtain ⟨fCase⟩ := fromFunction
  obtain ⟨aCase⟩ := fromArgument
  exact ⟨disjunctionElimination (.conjunctionRight (.conjunctionRight parts))
    (.implicationIntroduction fCase) (.implicationIntroduction aCase)⟩

theorem exact_ExchangeAuxiliaryMeasureStep (P : ExchangeImagePrograms) (F : Program 1)
    (dom dom' cod cod' f f' a a' l r : OTerm α)
    (src : TermMeasureFrame P F B Γ (auxiliaryTerm dom cod f a) (auxiliaryTerm dom' cod' f' a') l r) :
    D B Γ (eqn l r) := by
  let goal := eqn l r
  apply exact_PhysicalMeasurePair F true f f' goal
  intro β j Δ fl fr keep mf mf'
  apply exact_PhysicalMeasurePair F true (a.relabel j) (a'.relabel j) (goal.relabel j)
  intro γ k Θ al ar stay ma ma'
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have here := termMeasureFrameRename m Θ all src
  simp only [auxiliaryRename] at here
  have liftL := exchangeImageFork k Θ stay mf
  have liftR := exchangeImageFork k Θ stay mf'
  simp only [exchangeImageUnaryRename,Term.relabel_relabel] at liftL liftR
  have aL : D B Θ (unary (physicalMeasure F true) al (a.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using ma
  have aR : D B Θ (unary (physicalMeasure F true) ar (a'.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using ma'
  simp only [formulaRelabelComposition,goal,eqnRelabel]
  simpa only [m,Term.relabel_relabel] using
    (withChildren P F (dom.relabel m) (dom'.relabel m) (cod.relabel m) (cod'.relabel m)
      (f.relabel m) (f'.relabel m) (a.relabel m) (a'.relabel m) (fl.relabel k) (fr.relabel k) al ar
      (l.relabel m) (r.relabel m) here liftL liftR aL aR)

#print axioms exact_ExchangeAuxiliaryMeasureStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureAuxStepProofV1
