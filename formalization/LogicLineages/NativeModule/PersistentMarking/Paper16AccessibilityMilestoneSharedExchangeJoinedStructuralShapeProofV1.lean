module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! The original structural shape with the same joined window.
Target SHA-256 `bfa6e03669a8e7a7aeadfbb5c125ffd0bc7a06121266ae281684facf58618d62`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalAtomicRefinement (atomSource freeSource bottomSource)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt layout)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_HeadFromHeader)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneRawDepthChildAtomProofV1
  (exact_StoredAtomFromCarrierFields exact_PackedLambdaIsNonNeutral)
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralCasesProofV1 (exact_RawDepthApplicationCasesOnJoined)
open Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename typedRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (depthAt carrierOn typedOn)

attribute [local irreducible] programGraph

private abbrev F (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

private theorem useCase {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ)
    (p g : Formula α) (h : F B (p :: Γ) g) (premise : F B Δ (p.relabel j)) :
    F B Δ (g.relabel j) := by
  obtain ⟨h⟩ := h
  obtain ⟨rule⟩ := renameInto (show F B Γ (p.imp g) from ⟨Derivation.implicationIntroduction h⟩) j Δ keep
  obtain ⟨premise⟩ := premise
  exact ⟨Derivation.implicationElimination rule premise⟩

theorem exact_JoinedRawDepthShape : JoinedRawDepthShape := by
  intro S K W A s X base T V baseM cv tv Tg C Q Base scalar least transport selected guards
    codes finite stored0 stored1 stored3 c P depthCode boundCode headCode shapes typing ground
    τ _ α Γ n q goal depth carrier typed free bottom bound constructorCase lambdaCase applicationCase
  let B := sourceBody A.presentation c
  apply shapes α Γ q goal carrier
  intro tag arity listed β j Δ ctx ty raw fields keep report window self hdr length fieldsRead packed
  let qr := q.relabel j
  have rawAt : F B Δ (programGraph rawLeast raw ![qr]) := by
    obtain ⟨addr⟩ := report
    exact ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight addr))⟩
  have qTyped : D A.presentation c Δ (typedOn A τ qr) := by
    simpa only [typedRename] using renameInto typed j Δ keep
  have qCarrier : D A.presentation c Δ (carrierOn A c qr) := by
    simpa only [carrierRename] using renameInto carrier j Δ keep
  simp only [layout, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases fields with
    | nil => simp at length
    | cons stored rest =>
      have recognized := exact_StoredAtomFromCarrierFields s base Tg V tv baseM 0 2
        (by decide) stored0 B β Δ qr ctx ty raw stored (stored :: rest)
        report hdr fieldsRead.1 packed window
      apply useCase j Δ keep (atom freeSource q) goal free
      rw [atomRename, freeSource]
      exact recognized
  · cases fields with
    | nil => simp at length
    | cons stored rest =>
      have recognized := exact_StoredAtomFromCarrierFields s base Tg V tv baseM 1 2
        (by decide) stored1 B β Δ qr ctx ty raw stored (stored :: rest)
        report hdr fieldsRead.1 packed window
      apply useCase j Δ keep (atom P.bound q) goal bound
      simpa only [atomRename,boundCode,boundSource] using recognized
  · have notNeutral := exact_PackedLambdaIsNonNeutral B β Δ qr ctx ty raw fields report packed
    cases τ with
    | ground => exact (ground β Δ qr qCarrier qTyped notNeutral).map Derivation.explosion
    | arrow σ ρ =>
      apply useCase j Δ keep ((atom neutralSource q).not) goal (lambdaCase σ ρ rfl)
      change F B Δ ((atom neutralSource q).relabel j).not
      rw [atomRename]
      exact notNeutral
  · cases fields with
    | nil => simp at length
    | cons stored rest =>
      have recognized := exact_StoredAtomFromCarrierFields s base Tg V tv baseM 3 1
        (by decide) stored3 B β Δ qr ctx ty raw stored (stored :: rest)
        report hdr fieldsRead.1 packed window
      apply useCase j Δ keep (atom bottomSource q) goal bottom
      rw [atomRename, bottomSource]
      exact recognized
  · have recognized := exact_HeadFromHeader B β Δ qr raw 4 2 (by simp) rawAt hdr
    apply useCase j Δ keep (atom P.head q) goal constructorCase
    simpa only [atomRename,headCode] using recognized
  · have recognized := exact_HeadFromHeader B β Δ qr raw 5 5 (by simp) rawAt hdr
    apply useCase j Δ keep (atom P.head q) goal constructorCase
    simpa only [atomRename,headCode] using recognized
  · rcases fields with _ | ⟨dom, _ | ⟨cod, _ | ⟨fn, _ | ⟨arg, _ | ⟨extra, rest⟩⟩⟩⟩⟩ <;> simp at length
    have dp := renameInto depth j Δ keep
    simp only [depthAt,depthCode,programRename,binaryInputsRename,sucRelabel,zRelabel] at dp
    apply exact_RawDepthApplicationCasesOnJoined S K W A s X base T V baseM scalar least transport
      selected guards codes finite c τ typing β Δ (n.relabel j) qr ctx ty raw dom cod fn arg (goal.relabel j)
      dp qCarrier qTyped report window self packed
    intro σ inTypes γ l Ω x u retain fDepth fCarrier fTyped aDepth aCarrier aTyped accepted
    let m := l ∘ j
    have keepAll (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using retain _ (keep φ mem)
    have fAt : D A.presentation c Ω (depthAt P (n.relabel m) x) := by
      simpa only [depthAt,depthCode,rawDepthAt,Term.relabel_relabel,m] using fDepth
    have aAt : D A.presentation c Ω (depthAt P (n.relabel m) u) := by
      simpa only [depthAt,depthCode,rawDepthAt,Term.relabel_relabel,m] using aDepth
    rw [formulaRelabelComposition]
    exact applicationCase σ inTypes γ m Ω x u keepAll fAt fCarrier fTyped aAt aCarrier aTyped
      (by simpa only [qr,Term.relabel_relabel,m] using accepted)

#print axioms exact_JoinedRawDepthShape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeProofV1
