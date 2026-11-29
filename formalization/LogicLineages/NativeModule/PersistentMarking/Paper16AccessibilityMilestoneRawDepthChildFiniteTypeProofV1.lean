module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! Open introduction and elimination for the physical finite-result front.
Target SHA-256 `b954b1c9249a2f0a33f621b253d3133b135f19319bbbe3f15bd69703256871bd`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport headTransport projectionValue programRename valueUnique)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalOriginalOrderProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne byCases)

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem checkReport (s : Settings) (out : OTerm α) :
    D B Γ (programGraph (finiteResultCheck s) (suc z) ![suc out]) ↔
      D B Γ (literalMembership s.types out) := by
  let lst := Encodable.encode s.types
  let P : Fin 2 → Program 1 := ![literal 1 lst, .projection 0]
  have components : ∀ i, D B Γ (programGraph (P i) ((![numeral lst,out] : Fin 2 → OTerm α) i) ![out]) :=
    fun i => Fin.cases (literalGraph lst ![out])
      (Fin.cases (projectionValue 0 ![out]) (fun k => Fin.elim0 k)) i
  have pred : ∀ i : Fin 1, D B Γ (programGraph predecessor (![out] i) ![suc out]) := by
    intro i
    obtain rfl := Fin.eq_zero i
    exact predecessorSuccessor out
  constructor
  · intro h
    exact compositionRecover scratchMember P (suc z) ![out] ![numeral lst,out]
      (compositionRecover (grammarTypeAt s) (fun _ : Fin 1 => predecessor) (suc z) ![suc out]
        ![out] h pred) components
  · intro h
    exact compositionValue (grammarTypeAt s) (fun _ : Fin 1 => predecessor) (suc z) ![suc out] ![out]
      (compositionValue scratchMember P (suc z) ![out] ![numeral lst,out] h components) pred

private theorem outputReport (s : Settings) (seen out : OTerm α)
    (h : D B Γ (programGraph (finiteResultFilter s) (suc out) ![seen])) :
    D B Γ (eqn seen (suc out) ⊓ literalMembership s.types out) := by
  let F := finiteResultCheck s
  let H := programGraph F (suc z) ![seen]
  let xs : Fin 1 → OTerm α := ![seen]
  apply byCases H
  · have test : D B (H :: Γ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have read := successorBranchElim (normalize F) (constantZero 1) (.projection 0)
      (suc out) z xs (normalizeAccept F xs test) (addOne H h)
    obtain ⟨same⟩ := valueUnique (.projection 0) seen (suc out) xs (projectionValue 0 xs) read
    obtain ⟨member⟩ := (checkReport s out).mp
      (headTransport F (suc z) seen (suc out) Fin.elim0 ⟨same⟩ test)
    exact ⟨Derivation.conjunctionIntroduction same member⟩
  · have no : D B (H.not :: Γ) H.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have reject := zeroBranchElim (normalize F) (constantZero 1) (.projection 0)
      (suc out) xs (normalizeReject F xs no) (addOne H.not h)
    obtain ⟨bad⟩ := valueUnique (constantZero 1) (suc out) z xs reject (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

theorem exact_OpenFiniteResultBase : OpenFiniteResultBase := by
  intro s base B α Γ ctx raw out
  let goal := programGraph base (suc out) ![ctx,raw] ⊓ literalMembership s.types out
  constructor
  · intro held
    have done : D B Γ goal := by
      apply programCases base ![ctx,raw] goal
      intro β j Δ seen keep run
      rw [binaryInputsRename] at run
      have lifted := renameInto held j Δ keep
      simp only [programRename, binaryInputsRename, sucRelabel] at lifted
      have f : D B Δ (programGraph (finiteResultFilter s) (suc (out.relabel j)) ![seen]) :=
        compositionRecover (finiteResultFilter s) (fun _ : Fin 1 => base) (suc (out.relabel j))
          ![ctx.relabel j,raw.relabel j] ![seen] lifted (by
            intro i
            obtain rfl := Fin.eq_zero i
            exact run)
      obtain ⟨retained⟩ := outputReport s seen (out.relabel j) f
      obtain ⟨baseValue⟩ := outputTransport base seen (suc (out.relabel j))
        ![ctx.relabel j,raw.relabel j] ⟨Derivation.conjunctionLeft retained⟩ run
      simpa only [goal, conjunctionRename, programRename, binaryInputsRename, sucRelabel, membershipRename] using
        (show D B Δ (programGraph base (suc (out.relabel j)) ![ctx.relabel j,raw.relabel j] ⊓
          literalMembership s.types (out.relabel j)) from
          ⟨Derivation.conjunctionIntroduction baseValue (Derivation.conjunctionRight retained)⟩)
    obtain ⟨done⟩ := done
    exact ⟨⟨Derivation.conjunctionLeft done⟩, ⟨Derivation.conjunctionRight done⟩⟩
  · rintro ⟨run, member⟩
    let F := finiteResultCheck s
    let xs : Fin 1 → OTerm α := ![suc out]
    have on := normalizeAccept F xs ((checkReport s out).mpr member)
    have keep := successorBranchIntro (normalize F) (constantZero 1) (.projection 0)
      (suc out) z xs on (projectionValue 0 xs)
    apply compositionValue (finiteResultFilter s) (fun _ : Fin 1 => base)
      (suc out) ![ctx,raw] xs keep
    intro i
    obtain rfl := Fin.eq_zero i
    exact run

#print axioms exact_OpenFiniteResultBase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
