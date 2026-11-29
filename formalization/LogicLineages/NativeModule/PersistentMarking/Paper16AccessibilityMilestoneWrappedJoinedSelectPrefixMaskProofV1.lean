module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 e2316a0591183867a4fcdd217dde3787fca7cd498a957d3b3c97e0aaa1603495. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursion (lookup)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1 (exact_RawSelectPrefixGraphs)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectApplyPrefix rawSelectPrefixTerm)
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fieldOnTape (n tag : Nat) (side : Fin 3) (tape : Fin 3 → OTerm α)
    (fields : List (OTerm α)) (value : OTerm α)
    (shape : D B Γ (eqn (tape side) (rawCons (numeral tag) (packedBody fields))))
    (held : D B Γ (unary (field n) value (rawCons (numeral tag) (packedBody fields)))) :
    D B Γ (programGraph (frameSlot n side) value tape) :=
  onTape (field n) side value tape
    (exchangeImageUnaryTape (field n) (rawCons (numeral tag) (packedBody fields)) (tape side)
      value (shape.map symm) held)

theorem exact_RawSelectSeedFromReports : RawSelectSeedFromReports := by
  intro B α Γ ctx ty q w r p f ann label bs es flag index dom code selected extra reports
  let xs : Fin 3 → OTerm α := ![q,p,r]
  let qFields := [f,ann,suc label,bs,es]
  let pFields := [flag,index,dom]
  let qNode := labelOutput f ann (suc label) bs es
  let pNode := rawCons (numeral 2) (packedBody pFields)
  have source := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) qFields (literalGraph 5 ![qNode])).2
  have payload := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2) pFields (literalGraph 2 ![pNode])).2
  have fRead := fieldOnTape 0 2 1 xs pFields flag reports.payloadFields payload.1
  have iRead := fieldOnTape 1 2 1 xs pFields index reports.payloadFields payload.2.1
  let slot := if extra then 4 else 3
  let raw := if extra then es else bs
  have slots : D B Γ (programGraph (frameSlot slot 0) raw xs) := by
    apply fieldOnTape slot 5 0 xs qFields raw reports.numbered
    cases extra
    · exact source.2.2.2.1
    · exact source.2.2.2.2.1
  have parsed : D B Γ (programGraph (rawSelectDecodeSide slot) code xs) := by
    apply compositionValue parsedPayload ![frameSlot slot 0] code xs ![raw] reports.parsed
    intro i
    obtain rfl := Fin.eq_zero i
    exact slots
  have decoded : D B Γ (programGraph rawSelectDecoded code xs) := by
    cases extra
    · have flagZero : D B Γ (eqn flag z) := reports.flagValue
      have zero := outputTransport (frameSlot 0 1) flag z xs flagZero fRead
      exact zeroBranchIntro (frameSlot 0 1) (rawSelectDecodeSide 3) (rawSelectDecodeSide 4) code xs zero parsed
    · obtain ⟨n,positive⟩ : ∃ n : OTerm α, D B Γ (eqn flag (suc n)) := reports.flagValue
      have yes := outputTransport (frameSlot 0 1) flag (suc n) xs positive fRead
      exact successorBranchIntro (frameSlot 0 1) (rawSelectDecodeSide 3) (rawSelectDecodeSide 4) code n xs yes parsed
  apply compositionValue lookup ![frameSlot 1 1,rawSelectDecoded] selected xs ![index,code] reports.lookup
  exact fun i => Fin.cases iRead (Fin.cases decoded (fun noIndex => Fin.elim0 noIndex)) i

private theorem routeCases (Ann : Program 1) (routes : List (List Ty × Ty)) (xs : Fin 3 → OTerm α)
    (goal : Formula α)
    (run : D B Γ (programGraph (rawSelectPrefixBranches Ann routes) (suc z) xs))
    (use : ∀ (domains : List Ty) (τ : Ty), (domains,τ) ∈ routes →
      ∀ Δ : List (Formula α), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (programGraph (rawSelectPrefixTest Ann domains τ) (suc z) xs) → D B Δ goal) :
    D B Γ goal := by
  induction routes generalizing Γ with
  | nil =>
    have bad := valueUnique (constantZero 3) (suc z) z xs run (constantZeroValue xs)
    exact bad.map (fun h => Derivation.explosion (sucNeZeroApply h))
  | cons entry tail ih =>
    obtain ⟨ds,ty⟩ := entry
    let test := rawSelectPrefixTest Ann ds ty
    let first := programGraph test (suc z) xs
    apply stationaryCases ⟨excludedMiddle first⟩
    · exact use ds ty List.mem_cons_self (first :: Γ) (fun f found => List.mem_cons_of_mem _ found) hyp
    · have absent : D B (first.not :: Γ) first.not := hyp
      have rest := zeroBranchElim (normalize test) (rawSelectPrefixBranches Ann tail) (constantOne 3)
        (suc z) xs (normalizeReject test xs absent) (wk run)
      apply ih rest
      intro domains τ found Δ keep checked
      exact use domains τ (List.mem_cons_of_mem _ found) Δ
        (fun f held => keep f (List.mem_cons_of_mem _ held)) checked

private theorem compareFields (P Q : Program 3) (xs : Fin 3 → OTerm α) (a b : OTerm α)
    (check : D B Γ (programGraph (.composition equalityTest ![P,Q]) (suc z) xs))
    (left : D B Γ (programGraph P a xs)) (right : D B Γ (programGraph Q b xs)) :
    D B Γ (eqn a b) := by
  apply equalityOfAcceptance a b
  apply compositionRecover equalityTest ![P,Q] (suc z) xs ![a,b] check
  exact fun i => Fin.cases left (Fin.cases right (fun noIndex => Fin.elim0 noIndex)) i

set_option maxHeartbeats 800000 in
theorem exact_OpenPhysicalSelectPrefix : OpenPhysicalSelectPrefix := by
  intro Ann K B α Γ ctx ty q w r p f ann label bs es flag index rawDomains code selected selectedTy extra goal
    origin annotation admitted held use
  let xs : Fin 3 → OTerm α := ![q,p,r]
  have chosen := exact_RawSelectSeedFromReports B α Γ ctx ty q w r p f ann label bs es flag index rawDomains
    code selected extra origin
  have readType : D B Γ (programGraph (rawSelectType Ann) selectedTy xs) := by
    apply compositionValue Ann ![rawSelectSeed] selectedTy xs ![selected] annotation
    intro i
    obtain rfl := Fin.eq_zero i
    exact chosen
  have frameTy : D B Γ (programGraph (rawSelectTypeMember Ann K) (suc z) xs) := by
    apply compositionValue (literalMember (K.map encodeTy)) ![rawSelectType Ann] (suc z) xs ![selectedTy] admitted
    intro i
    obtain rfl := Fin.eq_zero i
    exact readType
  have branch := successorBranchElim (rawSelectTypeMember Ann K) (constantOne 3)
    (rawSelectPrefixBranches Ann (selectRoutes K)) (suc z) z xs frameTy held
  apply routeCases Ann (selectRoutes K) xs goal branch
  intro domains τ found Δ keep settled
  let lift {F : Formula α} (h : D B Γ F) : D B Δ F := h.map (Derivation.weakening keep)
  let childTy := encodeTy (ArrowPrefix domains τ)
  let rootTy := encodeTy τ
  let binderTape := pack (domains.map encodeTy)
  let first := Program.composition equalityTest ![rawSelectType Ann,literal 3 childTy]
  let second := Program.composition equalityTest ![frameSlot 1 0,literal 3 rootTy]
  let third := Program.composition equalityTest ![frameSlot 2 1,literal 3 binderTape]
  let last := Program.composition equalityTest ![rawSelectApplyPrefix τ rawSelectSeed domains,.projection 2]
  have one := conjunctionRecover first (conjunction second (conjunction third last)) xs settled
  have two := conjunctionRecover second (conjunction third last) xs (andR one)
  have three := conjunctionRecover third last xs (andR two)
  have chosenType := compareFields _ _ xs selectedTy (numeral childTy) (andL one)
    (lift readType) (literalGraph childTy xs)
  let qFields := [f,ann,suc label,bs,es]
  let pFields := [flag,index,rawDomains]
  let qNode := labelOutput f ann (suc label) bs es
  let pNode := rawCons (numeral 2) (packedBody pFields)
  have source := (packedNode (body := B) (Γ := Δ) (literal 1 5) (numeral 5) qFields (literalGraph 5 ![qNode])).2
  have cert := (packedNode (body := B) (Γ := Δ) (literal 1 2) (numeral 2) pFields (literalGraph 2 ![pNode])).2
  have ownerTy := compareFields _ _ xs ann (numeral rootTy) (andL two)
    (fieldOnTape 1 5 0 xs qFields ann (lift origin.numbered) source.2.1) (literalGraph rootTy xs)
  have slotTypes := compareFields _ _ xs rawDomains (numeral binderTape) (andL three)
    (fieldOnTape 2 2 1 xs pFields rawDomains (lift origin.payloadFields) cert.2.2.1) (literalGraph binderTape xs)
  have target := exact_RawSelectPrefixGraphs domains τ rawSelectSeed B α Δ q p r f ann label bs es selected
    (lift origin.numbered) (lift chosen)
  have output := compareFields _ _ xs (rawSelectPrefixTerm f label bs es τ selected domains) r (andR three)
    target (projectionValue 2 xs)
  exact use domains τ found Δ keep chosenType ownerTy slotTypes (output.map ID1Completion.InternalTagArithmeticSupportProof.symm)

#print axioms exact_RawSelectSeedFromReports
#print axioms exact_OpenPhysicalSelectPrefix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskProofV1
