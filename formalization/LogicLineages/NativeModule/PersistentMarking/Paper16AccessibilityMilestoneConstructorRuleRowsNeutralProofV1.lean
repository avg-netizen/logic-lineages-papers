module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverAuxFragmentLeafProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! The constructor recognizer's exact header report and the internal
neutral step reduction. Target SHA-256
7269b206de54f80cc3576e74e29ebeb7b986bed3da84f0ef5b84cdddc90684fa. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z sucRelabel zRelabel zSubst sucSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalCoverAuxFragmentLeafProof (headerZeroOfNotOne)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawLeast)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralFromHeader neutralSource rawHeader)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename reductsIntro)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary takeUnary moveReport packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
  (relabelOfSubst layerSubstOf layerApplyOf argumentsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (hyp wk mp conjunctionElim andL binaryVecSubst carrierRename typedRename computableRename)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowHop windowApp)
open Paper16AccessibilityMilestoneTypedRowsProofV2 (exact_WindowNeutralFacts)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph

section Raw

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawHeaderReported (tag arity : Nat) (raw : OTerm α)
    (held : Nonempty (Derivation body Γ (headerAt tag arity raw))) :
    Nonempty (Derivation body Γ (unary cellHead (numeral tag) raw)) := by
  apply exact_OpenCoverHeaderFields tag arity body α Γ raw _ held
  intro β j Δ fields _ _ _ same
  rw [unaryRename, numeralRename]
  have literalCell := canonicalCell (body := body) (Γ := Δ) (numeral tag : OTerm β) (packedBody fields)
  obtain ⟨row⟩ := literalCell
  obtain ⟨same⟩ := same
  exact headTransport cellHead (numeral tag) _ (raw.relabel j) ![] ⟨symm same⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight row)⟩

theorem exact_ConstructorHeadReport : ConstructorHeadReport := by
  intro body α Γ x goal held use
  apply programCases rawLeast ![x] goal
  intro β j Δ raw keep read
  rw [inputsRename] at read
  have held' := renamed held j Δ keep (atomRename _ _ _)
  let F := headerAt 5 5 raw
  apply byCases F
  · have tag : Nonempty (Derivation body (F :: Δ) (unary cellHead (numeral 5) raw)) :=
      rawHeaderReported 5 5 raw hyp
    exact use β j (F :: Δ) 5 raw (Or.inr rfl)
      (fun f hf => List.mem_cons_of_mem _ (keep f hf)) (wk read) tag
  · have nr : Nonempty (Derivation body (F.not :: Δ) (unary (header 5 5) z raw)) :=
      headerZeroOfNotOne 5 5 raw hyp
    have no := makeUnary (header 5 5) rawLeast z (x.relabel j) raw nr (wk read)
    have ord := zeroBranchElim numberedHeader ordinaryHeader (literal 1 1) (suc z) ![x.relabel j]
      no (wk held')
    have h := takeUnary (header 4 2) rawLeast (suc z) (x.relabel j) raw ord (wk read)
    exact use β j (F.not :: Δ) 4 raw (Or.inl rfl)
      (fun f hf => List.mem_cons_of_mem _ (keep f hf)) (wk read) (rawHeaderReported 4 2 raw h)

private theorem neutralFromReports (x : OTerm α)
    (shell : Nonempty (Derivation body Γ (unary addressGood (suc z) x)))
    (head : Nonempty (Derivation body Γ (atom constructorHead x))) :
    Nonempty (Derivation body Γ (atom neutralSource x)) := by
  apply exact_ConstructorHeadReport body α Γ x (atom neutralSource x) head
  intro β j Δ tag raw which keep read tagReport
  have pass := moveReport j Δ keep addressGood (suc z) x shell
  simp only [sucRelabel, zRelabel] at pass
  have packed := makeUnary cellHead rawLeast (numeral tag) (x.relabel j) raw tagReport read
  have different : tag ≠ 2 := by rcases which with rfl | rfl <;> decide
  have reject := equalityReject (body := body) (Gamma := Δ) (numeral tag : OTerm β) (numeral 2)
    ⟨Derivation.implicationIntroduction
      (numeralNeApply tag 2 different (Derivation.hypothesis List.mem_cons_self))⟩
  rw [atomRename]
  exact neutralFromHeader (x.relabel j) (numeral tag) pass packed reject

end Raw

theorem exact_ConstructorNeutralSource : ConstructorNeutralSource := by
  intro S K W A c win shape α Γ x held head
  apply shape α Γ x (atom neutralSource x) held
  intro tag arity _ β j Δ ctx ty raw fields keep report _ _ _ _ _ _
  rw [atomRename]
  exact neutralFromReports (x.relabel j) (andL report)
    (renamed head j Δ keep (atomRename _ _ _))

private theorem lexSubst {α β : Type} (Q : ConstructorPrograms) (y x : OTerm α)
    (ts : α → OTerm β) :
    (lexBelow Q y x).subst (fun a => emb (ts a)) = lexBelow Q (y.subst ts) (x.subst ts) := by
  simp only [lexBelow, programSubst, binaryVecSubst, sucSubst, zSubst]

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem smallerRename (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) {α β : Type} (x : OTerm α) (j : α → β) :
    (smallerOn A c P Q x).relabel j = smallerOn A c P Q (x.relabel j) := by
  apply relabelOfSubst j
  unfold smallerOn smaller
  apply layerSubstOf
  simp only [lexSubst, liftSubst, ← termRelabelAsSubst x j, Term.subst, Sum.elim_inr]

theorem exact_EarlierConstructorComputable : EarlierConstructorComputable := by
  intro S K W A c P Q τ hτ α Γ x y smaller held head args below typed
  let p := windowApp A
  let h := chosenH A.probes W
  let k := K.map formulaType
  have tc : D A.presentation c Γ (typedComputable p h k y) := by
    refine layerApplyOf A.presentation c p h P k
      (lexBelow Q (.var (.inr 0)) (x.relabel Sum.inl)) y (lexBelow Q y x)
      ?_ smaller held head args below
    simp only [lexSubst, witnessLift, Term.subst, Sum.elim_inr]
    rfl
  have at' : D A.presentation c Γ ((typedOn A τ y).imp (computableOn A τ y)) :=
    conjunctionElim _ tc _ (List.mem_map.mpr ⟨formulaType τ, List.mem_map.mpr ⟨τ,hτ,rfl⟩,rfl⟩)
  exact mp at' typed

theorem exact_ConstructorStepFromReducts : ConstructorStepFromReducts := by
  intro S K W A L₀ U c win P Q joined shape headCode reducts τ hτ α Γ x held typed head args smaller
  let B := sourceBody A.presentation c
  have head' : D A.presentation c Γ (atom constructorHead x) := by simpa only [headCode] using head
  have neutral := exact_ConstructorNeutralSource S K W A c win shape α Γ x held head'
  have facts := exact_WindowNeutralFacts S K W A L₀ U c joined (formulaType τ)
  apply facts.neutral α Γ x held neutral
  apply reductsIntro A.presentation (windowApp A) (windowHop A) c (formulaType τ) x
  intro β j Δ y keep step
  have source := renamed held j Δ keep (carrierRename _ _ _ _ _)
  have typed' := renamed typed j Δ keep (typedRename _ _ _ _)
  have head'' := renamed head j Δ keep (atomRename _ _ _)
  have args' := renamed args j Δ keep (argumentsRename _ _ _ _ _ _)
  have lower := renamed smaller j Δ keep (smallerRename A c P Q x j)
  obtain ⟨split⟩ := reducts τ hτ β Δ (x.relabel j) y source typed' head'' args' lower step
  have target := joined.arithmetic.directCarrier β Δ (x.relabel j) y step
  have bottom : Nonempty (Derivation B (atom bottomSource y :: Δ) (computableOn A τ y)) :=
    facts.bottom β _ y (wk target) hyp
  obtain ⟨got⟩ := bottom
  exact ⟨disjunctionElimination split (Derivation.implicationIntroduction got)
    (Derivation.implicationIntroduction (Derivation.hypothesis List.mem_cons_self))⟩

#print axioms exact_ConstructorHeadReport
#print axioms exact_ConstructorNeutralSource
#print axioms exact_EarlierConstructorComputable
#print axioms exact_ConstructorStepFromReducts

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
