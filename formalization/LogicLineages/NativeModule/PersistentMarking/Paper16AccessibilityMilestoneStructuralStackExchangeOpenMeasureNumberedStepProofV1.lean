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
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Preserve the numbered label, the permitted base permutation and exact
extra order, using the original physical join in all three cases. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureNumberedStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardNumbered)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFormationProofV2 (exact_OpenNumberedConstructorMeasureEquality)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2 (exact_PreviousStructuralMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2 (physicalMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withMeasures (bagInvariant : OpenRawBagMeasureInvariant) (P : ExchangeImagePrograms) (F : Program 1)
    (h k ty ty' label label' b b' e e' l r bl br el er : OTerm α)
    (src : TermMeasureFrame P F B Γ (numberedTerm h ty label b e) (numberedTerm k ty' label' b' e') l r)
    (mb : D B Γ (unary (physicalMeasure F false) bl b))
    (mb' : D B Γ (unary (physicalMeasure F false) br b'))
    (me : D B Γ (unary (physicalMeasure F false) el e))
    (me' : D B Γ (unary (physicalMeasure F false) er e')) :
    D B Γ (eqn l r) := by
  let first := numberedTerm h ty label b e
  let second := numberedTerm k ty' label' b' e'
  let key := pairTerm first second
  let Root := programGraph P.head (suc z) ![h,k] ⊓
    (programGraph rawExchangeBag (suc z) ![b,b'] ⊓ eqn e e')
  let Base := programGraph (imageExchange P false) (suc z) ![b,b'] ⊓ eqn e e'
  let Extra := eqn b b' ⊓ programGraph (imageExchange P false) (suc z) ![e,e']
  let Sub := eqn h k ⊓ (Base ⊔ Extra)
  have lowB := exact_OpenSparsePairStrict B α Γ b b' first second
    (exact_PackedRawFieldBound B α Γ (numeral 5) [h,ty,label,b,e] b (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 5) [k,ty',label',b',e'] b' (by simp))
  have lowE := exact_OpenSparsePairStrict B α Γ e e' first second
    (exact_PackedRawFieldBound B α Γ (numeral 5) [h,ty,label,b,e] e (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 5) [k,ty',label',b',e'] e' (by simp))
  obtain ⟨sa⟩ := (exact_GuardNumbered P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ h ty label b e).mp src.leftSyntax
  obtain ⟨sb⟩ := (exact_GuardNumbered P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ k ty' label' b' e').mp src.rightSyntax
  let bs : D B Γ (unary (imageSyntax P false) (suc z) b) := ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sa))⟩
  let bs' : D B Γ (unary (imageSyntax P false) (suc z) b') := ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sb))⟩
  let es : D B Γ (unary (imageSyntax P false) (suc z) e) := ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sa))⟩
  let es' : D B Γ (unary (imageSyntax P false) (suc z) e') := ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sb))⟩
  obtain ⟨parts⟩ := (exact_OpenExchangeTermParts P.head P.declaration rawExchangeBag
    5 5 B α Γ [h,ty,label,b,e] [k,ty',label',b',e'] (by decide) rfl rfl).mp src.source
  have labelEqual : D B Γ (eqn label label') := ⟨.conjunctionLeft (.conjunctionRight parts)⟩
  have build (Δ : List (Formula α)) (keep : ∀ p ∈ Γ, p ∈ Δ)
      (eqB : D B Δ (eqn bl br)) (eqE : D B Δ (eqn el er)) :
      D B Δ (eqn l r) := by
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    exact exact_OpenNumberedConstructorMeasureEquality F h k ty ty' label label' b b' e e' bl el l r
      (m labelEqual) (m mb) (exact_AlignPhysicalMeasure F false b' bl br eqB (m mb'))
      (m me) (exact_AlignPhysicalMeasure F false e' el er eqE (m me')) (m src.leftMeasure) (m src.rightMeasure)
  have atRoot : D B (Root :: Γ) (eqn l r) := by
    let Δ := Root :: Γ
    let keep : ∀ p ∈ Γ, p ∈ Δ := fun _ h => List.mem_cons_of_mem _ h
    have m {p : Formula α} : D B Γ p → D B Δ p := exchangeImageKeep Δ keep
    have h : Derivation B Δ Root := .hypothesis List.mem_cons_self
    apply build Δ keep
    · exact bagInvariant F B α Δ b b' bl br ⟨.conjunctionLeft (.conjunctionRight h)⟩ (m mb) (m mb')
    · exact exact_EqualPhysicalMeasure F false e e' el er ⟨.conjunctionRight (.conjunctionRight h)⟩ (m me) (m me')
  have atSub : D B (Sub :: Γ) (eqn l r) := by
    let Δ := Sub :: Γ
    have onBase : D B (Base :: Δ) (eqn l r) := by
      let Θ := Base :: Δ
      let keep : ∀ p ∈ Γ, p ∈ Θ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      have m {p : Formula α} : D B Γ p → D B Θ p := exchangeImageKeep Θ keep
      have h : Derivation B Θ Base := .hypothesis List.mem_cons_self
      apply build Θ keep
      · exact exact_PreviousStructuralMeasure P F false key b b' bl br
          (m lowB) (m src.earlier) (m bs) (m bs') ⟨.conjunctionLeft h⟩ (m mb) (m mb')
      · exact exact_EqualPhysicalMeasure F false e e' el er ⟨.conjunctionRight h⟩ (m me) (m me')
    have onExtra : D B (Extra :: Δ) (eqn l r) := by
      let Θ := Extra :: Δ
      let keep : ∀ p ∈ Γ, p ∈ Θ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      have m {p : Formula α} : D B Γ p → D B Θ p := exchangeImageKeep Θ keep
      have h : Derivation B Θ Extra := .hypothesis List.mem_cons_self
      apply build Θ keep
      · exact exact_EqualPhysicalMeasure F false b b' bl br ⟨.conjunctionLeft h⟩ (m mb) (m mb')
      · exact exact_PreviousStructuralMeasure P F false key e e' el er
          (m lowE) (m src.earlier) (m es) (m es') ⟨.conjunctionRight h⟩ (m me) (m me')
    have cases : Derivation B Δ Sub := .hypothesis List.mem_cons_self
    obtain ⟨one⟩ := onBase
    obtain ⟨two⟩ := onExtra
    exact ⟨disjunctionElimination (.conjunctionRight cases) (.implicationIntroduction one) (.implicationIntroduction two)⟩
  obtain ⟨yes⟩ := atRoot
  obtain ⟨stay⟩ := atSub
  exact ⟨disjunctionElimination (.conjunctionRight (.conjunctionRight parts))
    (.implicationIntroduction yes) (.implicationIntroduction stay)⟩

theorem exact_ExchangeNumberedMeasureStep (bagInvariant : OpenRawBagMeasureInvariant) (P : ExchangeImagePrograms)
    (F : Program 1) (h k ty ty' label label' b b' e e' l r : OTerm α)
    (src : TermMeasureFrame P F B Γ (numberedTerm h ty label b e) (numberedTerm k ty' label' b' e') l r) :
    D B Γ (eqn l r) := by
  let goal := eqn l r
  apply exact_PhysicalMeasurePair F false b b' goal
  intro β j Δ bl br keep mb mb'
  apply exact_PhysicalMeasurePair F false (e.relabel j) (e'.relabel j) (goal.relabel j)
  intro γ k₁ Θ el er stay me me'
  let m := k₁ ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k₁ p) ▸ stay (p.relabel j) (keep p hp)
  have here := termMeasureFrameRename m Θ all src
  simp only [numberedRename] at here
  have leftB := exchangeImageFork k₁ Θ stay mb
  have rightB := exchangeImageFork k₁ Θ stay mb'
  simp only [exchangeImageUnaryRename,Term.relabel_relabel] at leftB rightB
  have eL : D B Θ (unary (physicalMeasure F false) el (e.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using me
  have eR : D B Θ (unary (physicalMeasure F false) er (e'.relabel m)) := by
    simpa only [m,Term.relabel_relabel] using me'
  simp only [formulaRelabelComposition,goal,eqnRelabel]
  simpa only [m,Term.relabel_relabel] using
    (withMeasures bagInvariant P F (h.relabel m) (k.relabel m) (ty.relabel m) (ty'.relabel m)
      (label.relabel m) (label'.relabel m) (b.relabel m) (b'.relabel m) (e.relabel m) (e'.relabel m)
      (l.relabel m) (r.relabel m) (bl.relabel k₁) (br.relabel k₁) el er here leftB rightB eL eR)

#print axioms exact_ExchangeNumberedMeasureStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureNumberedStepProofV1
