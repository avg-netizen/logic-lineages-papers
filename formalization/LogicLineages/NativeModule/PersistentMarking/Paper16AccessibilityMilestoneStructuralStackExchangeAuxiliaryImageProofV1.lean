module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Retain the varying function or argument and the unchanged type fields of the actual auxiliary image.
Frozen target SHA-256 `c804c3e722de5e9ed8a4242f63918f8195fc9124566a73e24981e80cf35d0890`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionRight exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem onPair (H : Program 2) (Dec : Program 1) (Bag : Program 2) (v : Bool)
    (dom dom' cod cod' f f' a a' : OTerm α)
    (dEq : D B Γ (eqn dom dom')) (cEq : D B Γ (eqn cod cod'))
    (fixed : D B Γ (if v then eqn a a' else eqn f f'))
    (changeValue : D B Γ (rawExchangeImage (exchangeProjection true H Dec Bag)
      (if v then f else a) (if v then f' else a'))) :
    D B Γ (rawExchangeImage (exchangeProjection true H Dec Bag)
      (auxiliaryTerm dom cod f a) (auxiliaryTerm dom' cod' f' a')) := by
  let X := exchangeProjection true H Dec Bag
  let l := auxiliaryTerm dom cod f a
  let r := auxiliaryTerm dom' cod' f' a'
  let P := eqn (if v then f else a) (if v then f' else a')
  let Q := programGraph X (suc z) ![if v then f else a,if v then f' else a']
  apply exact_ExchangeDisjunctionMap B α Γ P Q (eqn l r) (programGraph X (suc z) ![l,r]) _ _ changeValue
  · let Δ := P :: Γ
    let move {p : Formula α} (h : D B Γ p) : D B Δ p :=
      h.map (Derivation.weakening (fun _ mem => List.mem_cons_of_mem _ mem))
    have mapped : D B Δ P := ⟨.hypothesis List.mem_cons_self⟩
    apply exact_PackedEndpointCongruence B α Δ 6 [dom,cod,f,a] [dom',cod',f',a']
    refine .cons (move dEq) (.cons (move cEq) ?_)
    cases v
    · exact .cons (move fixed) (.cons mapped .nil)
    · exact .cons mapped (.cons (move fixed) .nil)
  · let Δ := Q :: Γ
    let move {p : Formula α} (h : D B Γ p) : D B Δ p :=
      h.map (Derivation.weakening (fun _ mem => List.mem_cons_of_mem _ mem))
    let F := programGraph X (suc z) ![f,f'] ⊓ eqn a a'
    let A := eqn f f' ⊓ programGraph X (suc z) ![a,a']
    obtain ⟨same⟩ := move fixed
    have piece : Derivation B Δ Q := .hypothesis List.mem_cons_self
    have alternative : D B Δ (F ⊔ A) := by
      cases v
      · exact exact_ExchangeDisjunctionRight B α Δ F A ⟨.conjunctionIntroduction same piece⟩
      · exact exact_ExchangeDisjunctionLeft B α Δ F A ⟨.conjunctionIntroduction piece same⟩
    have finish := (exact_OpenExchangeTermParts H Dec Bag 6 4 B α Δ
      [dom,cod,f,a] [dom',cod',f',a'] (by decide) rfl rfl).mpr
    obtain ⟨d⟩ := move dEq
    obtain ⟨c⟩ := move cEq
    obtain ⟨alt⟩ := alternative
    exact finish ⟨.conjunctionIntroduction d (.conjunctionIntroduction c alt)⟩

theorem exact_OpenExchangeAuxiliaryImage : OpenExchangeAuxiliaryImage := by
  intro H Dec Bag bound B α Γ input depth dom dom' cod cod' f f' a a' mf mf' ma ma'
    X source target out out' old leftFn rightFn leftArg rightArg earlier
  refine ⟨exact_MatrixProjectedApplication bound B α Γ input depth dom cod f a mf ma leftFn leftArg,
    exact_MatrixProjectedApplication bound B α Γ input depth dom' cod' f' a' mf' ma' rightFn rightArg,?_⟩
  obtain ⟨facts⟩ := (exact_OpenExchangeTermParts H Dec Bag 6 4 B α Γ [dom,cod,f,a] [dom',cod',f',a']
    (by decide) rfl rfl).mp old
  let fnChoice := programGraph X (suc z) ![f,f'] ⊓ eqn a a'
  let argChoice := eqn f f' ⊓ programGraph X (suc z) ![a,a']
  let goal := rawExchangeImage X out out'
  have onFn : D B (fnChoice::Γ) goal := by
    let Δ := fnChoice :: Γ
    let keep (p : Formula α) (h : p ∈ Γ) : p ∈ Δ := List.mem_cons_of_mem _ h
    let move {p : Formula α} (h : D B Γ p) : D B Δ p := h.map (Derivation.weakening keep)
    let chosen : Derivation B Δ fnChoice := .hypothesis List.mem_cons_self
    let d : Derivation B Δ (eqn dom dom') := Derivation.weakening keep (.conjunctionLeft facts)
    let c : Derivation B Δ (eqn cod cod') := Derivation.weakening keep (.conjunctionLeft (.conjunctionRight facts))
    have smaller := exact_OpenSparsePairStrict B α Δ f f' source target
      (exact_PackedRawFieldBound B α Δ (numeral 6) [dom,cod,f,a] f (by simp))
      (exact_PackedRawFieldBound B α Δ (numeral 6) [dom',cod',f',a'] f' (by simp))
    have fixed := exact_EqualMatrixColumns true bound B α Δ input depth a a' ma ma'
      ⟨.conjunctionRight chosen⟩ (move leftArg) (move rightArg)
    have varying := earlier Δ f f' mf mf' keep smaller ⟨.conjunctionLeft chosen⟩
      (move leftFn) (move rightFn)
    exact onPair H Dec Bag true dom dom' cod cod' mf mf' ma ma' ⟨d⟩ ⟨c⟩ fixed varying
  have onArg : D B (argChoice::Γ) goal := by
    let Δ := argChoice :: Γ
    let keep (p : Formula α) (h : p ∈ Γ) : p ∈ Δ := List.mem_cons_of_mem _ h
    let move {p : Formula α} (h : D B Γ p) : D B Δ p := h.map (Derivation.weakening keep)
    let chosen : Derivation B Δ argChoice := .hypothesis List.mem_cons_self
    let d : Derivation B Δ (eqn dom dom') := Derivation.weakening keep (.conjunctionLeft facts)
    let c : Derivation B Δ (eqn cod cod') := Derivation.weakening keep (.conjunctionLeft (.conjunctionRight facts))
    have smaller := exact_OpenSparsePairStrict B α Δ a a' source target
      (exact_PackedRawFieldBound B α Δ (numeral 6) [dom,cod,f,a] a (by simp))
      (exact_PackedRawFieldBound B α Δ (numeral 6) [dom',cod',f',a'] a' (by simp))
    have fixed := exact_EqualMatrixColumns true bound B α Δ input depth f f' mf mf'
      ⟨.conjunctionLeft chosen⟩ (move leftFn) (move rightFn)
    have varying := earlier Δ a a' ma ma' keep smaller ⟨.conjunctionRight chosen⟩
      (move leftArg) (move rightArg)
    exact onPair H Dec Bag false dom dom' cod cod' mf mf' ma ma' ⟨d⟩ ⟨c⟩ fixed varying
  obtain ⟨fCase⟩ := onFn
  obtain ⟨aCase⟩ := onArg
  exact ⟨disjunctionElimination (.conjunctionRight (.conjunctionRight facts))
    (.implicationIntroduction fCase) (.implicationIntroduction aCase)⟩

#print axioms exact_OpenExchangeAuxiliaryImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageProofV1
