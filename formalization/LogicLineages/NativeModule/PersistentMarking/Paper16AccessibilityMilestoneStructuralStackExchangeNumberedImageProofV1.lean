module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Preserve both literal stamps and each actual selected alternative through the numbered matrix row.
Frozen target SHA-256 `dd7cbc1d9e8261c7a573994a3de0a0f4327e85faf50a9b1bb95ef9a16a788d98`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionRight exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1 (exact_OpenExchangeBagImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem liftInner (H : Program 2) (Dec : Program 1)
    (h k ty ty' mark mark' b b' e e' : OTerm α)
    (labelEq : D B Γ (eqn h k))
    (typeEq : D B Γ (eqn ty ty')) (stampEq : D B Γ (eqn mark mark'))
    (assumeBase : Bool)
    (fixed : D B Γ (if assumeBase then eqn e e' else eqn b b'))
    (changed : D B Γ (rawExchangeImage (exchangeProjection false H Dec rawExchangeBag)
      (if assumeBase then b else e) (if assumeBase then b' else e'))) :
    D B Γ (rawExchangeImage (exchangeProjection true H Dec rawExchangeBag)
      (numberedTerm h ty mark b e) (numberedTerm k ty' mark' b' e')) := by
  let X := exchangeProjection true H Dec rawExchangeBag
  let Y := exchangeProjection false H Dec rawExchangeBag
  let out := numberedTerm h ty mark b e
  let out' := numberedTerm k ty' mark' b' e'
  let eq := eqn (if assumeBase then b else e) (if assumeBase then b' else e')
  let related := programGraph Y (suc z) ![if assumeBase then b else e,if assumeBase then b' else e']
  let accepts := programGraph X (suc z) ![out,out']
  apply exact_ExchangeDisjunctionMap B α Γ eq related (eqn out out') accepts _ _ changed
  · let Δ := eq :: Γ
    let moved {p : Formula α} (report : D B Γ p) : D B Δ p :=
      report.map (Derivation.weakening (fun _ v => List.mem_cons_of_mem _ v))
    have newEq : D B Δ eq := ⟨.hypothesis List.mem_cons_self⟩
    apply exact_PackedEndpointCongruence B α Δ 5 [h,ty,mark,b,e] [k,ty',mark',b',e']
    refine .cons (moved labelEq) (.cons (moved typeEq) (.cons (moved stampEq) ?_))
    cases assumeBase
    · exact .cons (moved fixed) (.cons newEq .nil)
    · exact .cons newEq (.cons (moved fixed) .nil)
  · let Δ := related :: Γ
    let moved {p : Formula α} (report : D B Γ p) : D B Δ p :=
      report.map (Derivation.weakening (fun _ v => List.mem_cons_of_mem _ v))
    let BP := programGraph Y (suc z) ![b,b'] ⊓ eqn e e'
    let EP := eqn b b' ⊓ programGraph Y (suc z) ![e,e']
    let HP := programGraph H (suc z) ![h,k] ⊓ (programGraph rawExchangeBag (suc z) ![b,b'] ⊓ eqn e e')
    let XP := eqn h k ⊓ (BP ⊔ EP)
    have holds : Derivation B Δ related := .hypothesis List.mem_cons_self
    obtain ⟨fix⟩ := moved fixed
    have alt : D B Δ (BP ⊔ EP) := by
      cases assumeBase
      · exact exact_ExchangeDisjunctionRight B α Δ BP EP ⟨.conjunctionIntroduction fix holds⟩
      · exact exact_ExchangeDisjunctionLeft B α Δ BP EP ⟨.conjunctionIntroduction holds fix⟩
    obtain ⟨headEq⟩ := moved labelEq
    have leaf := exact_ExchangeDisjunctionRight B α Δ HP XP ⟨.conjunctionIntroduction headEq (Classical.choice alt)⟩
    obtain ⟨d⟩ := moved typeEq
    obtain ⟨kEq⟩ := moved stampEq
    exact (exact_OpenExchangeTermParts H Dec rawExchangeBag 5 5 B α Δ
      [h,ty,mark,b,e] [k,ty',mark',b',e'] (by decide) rfl rfl).mpr
      ⟨.conjunctionIntroduction d (.conjunctionIntroduction kEq (Classical.choice leaf))⟩

theorem exact_OpenExchangeNumberedImage : OpenExchangeNumberedImage := by
  intro H Dec bound B α Γ input depth h k ty ty' mark mark' bs bs' es es' b b' e e'
    X Y source target out out' old baseL baseR extraL extraR earlier
  refine ⟨exact_MatrixProjectedNumbered bound B α Γ input depth h ty mark bs es b e baseL extraL,
    exact_MatrixProjectedNumbered bound B α Γ input depth k ty' mark' bs' es' b' e' baseR extraR,?_⟩
  obtain ⟨oldFacts⟩ := (exact_OpenExchangeTermParts H Dec rawExchangeBag 5 5 B α Γ
    [h,ty,mark,bs,es] [k,ty',mark',bs',es'] (by decide) rfl rfl).mp old
  have typeEq : Derivation B Γ (eqn ty ty') := .conjunctionLeft oldFacts
  have stampEq : Derivation B Γ (eqn mark mark') := .conjunctionLeft (.conjunctionRight oldFacts)
  let headGraph := programGraph H (suc z) ![h,k]
  let HP := headGraph ⊓ (programGraph rawExchangeBag (suc z) ![bs,bs'] ⊓ eqn es es')
  let BC := programGraph Y (suc z) ![bs,bs'] ⊓ eqn es es'
  let EC := eqn bs bs' ⊓ programGraph Y (suc z) ![es,es']
  let CP := eqn h k ⊓ (BC ⊔ EC)
  let goal := rawExchangeImage X out out'
  have chooseHead : D B (HP :: Γ) goal := by
    let Δ := HP :: Γ
    let keep (p : Formula α) (hp : p ∈ Γ) : p ∈ Δ := List.mem_cons_of_mem _ hp
    let move {p : Formula α} (proof : D B Γ p) : D B Δ p := proof.map (Derivation.weakening keep)
    let seen : Derivation B Δ HP := .hypothesis List.mem_cons_self
    obtain ⟨bagged⟩ := exact_OpenExchangeBagImage bound B α Δ input depth bs bs' b b'
      ⟨.conjunctionLeft (.conjunctionRight seen)⟩ (move baseL) (move baseR)
    obtain ⟨same⟩ := exact_EqualMatrixColumns false bound B α Δ input depth es es' e e'
      ⟨.conjunctionRight (.conjunctionRight seen)⟩ (move extraL) (move extraR)
    let termHead := headGraph ⊓ (programGraph rawExchangeBag (suc z) ![b,b'] ⊓ eqn e e')
    let termChild := eqn h k ⊓ ((programGraph Y (suc z) ![b,b'] ⊓ eqn e e') ⊔
      (eqn b b' ⊓ programGraph Y (suc z) ![e,e']))
    obtain ⟨alt⟩ := exact_ExchangeDisjunctionLeft B α Δ termHead termChild
      ⟨.conjunctionIntroduction (.conjunctionLeft seen) (.conjunctionIntroduction bagged same)⟩
    have closed := (exact_OpenExchangeTermParts H Dec rawExchangeBag 5 5 B α Δ
      [h,ty,mark,b,e] [k,ty',mark',b',e'] (by decide) rfl rfl).mpr
      ⟨.conjunctionIntroduction (Derivation.weakening keep typeEq)
        (.conjunctionIntroduction (Derivation.weakening keep stampEq) alt)⟩
    exact exact_ExchangeDisjunctionRight B α Δ (eqn out out') (programGraph X (suc z) ![out,out']) closed
  have chooseChild : D B (CP :: Γ) goal := by
    let Δ := CP :: Γ
    let seen : Derivation B Δ CP := .hypothesis List.mem_cons_self
    have useBase : D B (BC :: Δ) goal := by
      let Ω := BC :: Δ
      let keep (p : Formula α) (hp : p ∈ Γ) : p ∈ Ω := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
      let move {p : Formula α} (proof : D B Γ p) : D B Ω p := proof.map (Derivation.weakening keep)
      let branch : Derivation B Ω BC := .hypothesis List.mem_cons_self
      have smaller := exact_OpenSparsePairStrict B α Ω bs bs' source target
        (exact_PackedRawFieldBound B α Ω (numeral 5) [h,ty,mark,bs,es] bs (by simp))
        (exact_PackedRawFieldBound B α Ω (numeral 5) [k,ty',mark',bs',es'] bs' (by simp))
      have fixed := exact_EqualMatrixColumns false bound B α Ω input depth es es' e e'
        ⟨.conjunctionRight branch⟩ (move extraL) (move extraR)
      have varying := earlier Ω bs bs' b b' keep smaller ⟨.conjunctionLeft branch⟩ (move baseL) (move baseR)
      exact liftInner H Dec h k ty ty' mark mark' b b' e e'
        ⟨.conjunctionLeft (Derivation.weakening (fun _ hp => List.mem_cons_of_mem _ hp) seen)⟩
        ⟨Derivation.weakening keep typeEq⟩ ⟨Derivation.weakening keep stampEq⟩ true fixed varying
    have useExtras : D B (EC :: Δ) goal := by
      let Ω := EC :: Δ
      let keep (p : Formula α) (hp : p ∈ Γ) : p ∈ Ω := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
      let move {p : Formula α} (proof : D B Γ p) : D B Ω p := proof.map (Derivation.weakening keep)
      let branch : Derivation B Ω EC := .hypothesis List.mem_cons_self
      have smaller := exact_OpenSparsePairStrict B α Ω es es' source target
        (exact_PackedRawFieldBound B α Ω (numeral 5) [h,ty,mark,bs,es] es (by simp))
        (exact_PackedRawFieldBound B α Ω (numeral 5) [k,ty',mark',bs',es'] es' (by simp))
      have fixed := exact_EqualMatrixColumns false bound B α Ω input depth bs bs' b b'
        ⟨.conjunctionLeft branch⟩ (move baseL) (move baseR)
      have varying := earlier Ω es es' e e' keep smaller ⟨.conjunctionRight branch⟩ (move extraL) (move extraR)
      exact liftInner H Dec h k ty ty' mark mark' b b' e e'
        ⟨.conjunctionLeft (Derivation.weakening (fun _ hp => List.mem_cons_of_mem _ hp) seen)⟩
        ⟨Derivation.weakening keep typeEq⟩ ⟨Derivation.weakening keep stampEq⟩ false fixed varying
    obtain ⟨l⟩ := useBase
    obtain ⟨r⟩ := useExtras
    exact ⟨disjunctionElimination (.conjunctionRight seen) (.implicationIntroduction l) (.implicationIntroduction r)⟩
  obtain ⟨p⟩ := chooseHead
  obtain ⟨q⟩ := chooseChild
  exact ⟨disjunctionElimination (.conjunctionRight (.conjunctionRight oldFacts))
    (.implicationIntroduction p) (.implicationIntroduction q)⟩

#print axioms exact_OpenExchangeNumberedImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedImageProofV1
