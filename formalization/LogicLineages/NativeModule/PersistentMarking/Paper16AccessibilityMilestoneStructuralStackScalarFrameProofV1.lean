module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarSelfProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Positive scalar reports retain their actual physical context and type.
Frozen target SHA-256 `62e1afe852db66ca6ccbef58af554a4c587b65f6ece1c1aa12b5a9235d30ce2d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions
  (addressScalar shapeChecks coordinateCall)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar storedTypeIn)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open NumberedWindowInternalLiteralFiniteScalarSelfProof (exact_OpenLiteralFiniteScalarSelf)
open Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem addressFromShell (q ctx ty raw : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn q (addressTerm ctx ty raw)))) :
    Nonempty (Derivation B Γ (addressReport q ctx ty raw)) := by
  let a := addressTerm ctx ty raw
  obtain ⟨concrete⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty raw
  have move (P : Program 1) (out : OTerm α) (h : Derivation B Γ (unary P out a)) :
      Derivation B Γ (unary P out q) :=
    Classical.choice (headTransport P out a q Fin.elim0 (same.map symm) ⟨h⟩)
  let fields := Derivation.conjunctionRight concrete
  let rest := Derivation.conjunctionRight fields
  exact ⟨.conjunctionIntroduction (move addressGood (suc z) (.conjunctionLeft concrete))
    (.conjunctionIntroduction (move rawContext ctx (.conjunctionLeft fields))
      (.conjunctionIntroduction (move rawResult ty (.conjunctionLeft rest))
        (move rawLeast raw (.conjunctionRight rest))))⟩

theorem exact_FiniteScalarFrameCases : FiniteScalarFrameCases := by
  intro cv tv Q L codes B α Γ q goal i held use
  let pre := addressScalar cv tv Q L
  obtain ⟨whole⟩ := conjunctionRecover pre (storedTypeIn codes) ![q] held
  obtain ⟨base⟩ := conjunctionRecover (shapeChecks cv tv) (coordinateCall Q L) ![q]
    ⟨Derivation.conjunctionLeft whole⟩
  obtain ⟨checks⟩ := conjunctionRecover addressGood (conjunction (applyUnary cv rawContext)
    (applyUnary tv rawResult)) ![q] ⟨Derivation.conjunctionLeft base⟩
  apply exact_OpenCoverHeaderFields 3 3 B α Γ q goal ⟨Derivation.conjunctionLeft checks⟩
  intro β j Δ fields keep len _ shell
  rcases fields with _ | ⟨ctx,_ | ⟨ty,_ | ⟨raw,_ | ⟨unexpected,rest⟩⟩⟩⟩ <;> simp at len
  let original := q.relabel j
  have described := addressFromShell original ctx ty raw shell
  have accepted : Nonempty (Derivation B Γ (unary i (suc z) q)) := held
  have live := renameInto accepted j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at live
  obtain ⟨context,typed,window,selfLeast,_⟩ :=
    exact_OpenLiteralFiniteScalarSelf cv tv Q L codes original ctx ty raw described live
  exact use β j Δ ctx ty raw keep shell described context typed window selfLeast

#print axioms exact_FiniteScalarFrameCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameProofV1
