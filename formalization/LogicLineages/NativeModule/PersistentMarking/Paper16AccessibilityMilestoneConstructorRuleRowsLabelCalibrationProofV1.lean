module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticMarkRootChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof

/-! The canonical tests accept every original typed mark/lower tape. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticMarkRootChecks (exact_MarkRoot exact_LowerRoot)
open NumberedWindowArithmeticMarkRootTargets (rootOn)
open NumberedWindowArithmeticPathCheckBits (between)
open NumberedWindowArithmeticRawWitnessCodeChecks (exact_RawRootWitnessCodec)
open NumberedWindowArithmeticScalarChecks (exact_LeastRepresentative)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowConstructorArgumentAddresses (Slots slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration packedLeast encodeState)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowRawWitnessRootBits (rootBit)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowTypingBitsChecks (exact_LiteralTermEquality)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
  (exact_OrdinaryPrimaryCoordinates exact_NumberedPrimaryCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
  (exact_OrdinarySourceProfile exact_NumberedSourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1
  (exact_CanonicalEndpointEvaluation exact_LabelGateEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1 (SharedLabelFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
  (exact_LabelRootPayloads exact_TypedRawLabelEndpoints)

private theorem leastReport (S : Spine.Signature) (K Γ : List Ty) (L : Program 3) (τ : Ty) (q : NTerm)
    (closed : DecisionSourceUniverse.Closed K) (fit : ActualLeastCalibration (fixed S K) L)
    (window : InWindow S K (finiteC Γ) τ q) :
    ∃ r : NTerm, Primary S K (finiteC Γ) τ q r ∧
      evaluate L (pack (Γ.map encodeTy) ::ᵥ encodeTy τ ::ᵥ encodeTerm q ::ᵥ nil) = encodeTerm r+1 := by
  obtain ⟨k,r,least,_,code,_,related,_,_⟩ := exact_LeastCodeSpecification S K Γ τ q closed window
  refine ⟨r,related,?_⟩
  rw [fit,packedLeast,unpackPacked,code]
  change encodeState (NumberedWindowScalarAlgorithm.least (fixed S K) (Γ.map encodeTy) (encodeTy τ)
    (encodeTerm q)) = k+1
  rw [exact_LeastRepresentative S K Γ τ,exact_TermCodec.2.1]
  simpa only [Option.bind_some,least,encodeState]

private theorem sameSourceBags (S : Spine.Signature) (K Γ : List Ty) (slotLeast : Program 3)
    (i : Program 1) (xs : NArgs) (extra : Bool) (x y : Nat)
    (left : ∃ codes, Slots S K Γ xs codes ∧
      run (scratchBag i slotLeast (K.map encodeTy) extra) x = numbersNumber (codes.insertionSort (· ≤ ·)) ∧
      run (coordinateBag i slotLeast (K.map encodeTy) extra) x = pack (codes.insertionSort (· ≤ ·)))
    (right : ∃ codes, Slots S K Γ xs codes ∧
      run (scratchBag i slotLeast (K.map encodeTy) extra) y = numbersNumber (codes.insertionSort (· ≤ ·)) ∧
      run (coordinateBag i slotLeast (K.map encodeTy) extra) y = pack (codes.insertionSort (· ≤ ·))) :
    run (scratchBag i slotLeast (K.map encodeTy) extra) y =
      run (scratchBag i slotLeast (K.map encodeTy) extra) x ∧
    run (coordinateBag i slotLeast (K.map encodeTy) extra) y =
      run (coordinateBag i slotLeast (K.map encodeTy) extra) x := by
  obtain ⟨a,ha,sa,ca⟩ := left
  obtain ⟨b,hb,sb,cb⟩ := right
  have codes : a = b := by
    have same : a.map some = b.map some := ha.symm.trans hb
    have unmapped := congrArg (List.map (fun v : Option Nat => v.getD 0)) same
    simpa [List.map_map,Function.comp_def] using unmapped
  subst b
  exact ⟨sb.trans sa.symm,cb.trans ca.symm⟩

private theorem markAccepts (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (f : Head) (bs : NArgs) (k w : Nat)
    (closed : DecisionSourceUniverse.Closed K) (iFit : ScalarFit i (scalar (fixed S K)))
    (wFit : ActualPackedWindow (fixed S K) W) (lFit : ActualLeastCalibration (fixed S K) L)
    (rank : Q.rank = headRank S K)
    (base : Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false)
    (left : InWindow S K (finiteC Γ) f.result (.ordinary f bs))
    (right : InWindow S K (finiteC Γ) f.result (.numbered f f.result k bs .nil)) :
    evaluate (atCanonicalEndpoints L (canonicalMark i (guardedChildLeast W L) (K.map encodeTy) Q))
      (pack (Γ.map encodeTy) ::ᵥ encodeTy f.result ::ᵥ encodeTerm (.ordinary f bs) ::ᵥ
        w ::ᵥ encodeTerm (.numbered f f.result k bs .nil) ::ᵥ nil) = 1 := by
  let slotLeast := guardedChildLeast W L
  obtain ⟨s,sourceClass,sourceLeast⟩ := leastReport S K Γ L f.result (.ordinary f bs) closed lFit left
  obtain ⟨t,targetClass,targetLeast⟩ := leastReport S K Γ L f.result (.numbered f f.result k bs .nil) closed lFit right
  let x := sourceAddress Γ f.result s
  let y := sourceAddress Γ f.result t
  have leftSource := exact_OrdinarySourceProfile S K Γ i W L f bs closed iFit wFit lFit left
  have rightSource := exact_NumberedSourceProfile S K Γ i W L f f.result k bs .nil closed iFit wFit lFit right
  have leftCanonical := exact_OrdinaryPrimaryCoordinates S K Γ i W L f bs s closed iFit wFit lFit left sourceClass
  have rightCanonical := exact_NumberedPrimaryCoordinates S K Γ i W L f f.result k bs .nil t
    closed iFit wFit lFit right targetClass
  have same := sameSourceBags S K Γ slotLeast i bs false _ _ leftSource.base rightSource.base
  have fields : SharedLabelFields i slotLeast (K.map encodeTy) Q y x := by
    constructor
    · rw [rank,← rightCanonical.rank,← leftCanonical.rank,rightSource.rank,leftSource.rank]
    · rw [base,← rightCanonical.coordinate false,← leftCanonical.coordinate false]
      exact same.2
    · rw [← rightCanonical.scratch false,← leftCanonical.scratch false]
      exact same.1
    · exact rightCanonical.numbered.symm.trans rightSource.header.2.1
  have ordinary := leftCanonical.ordinary.symm.trans leftSource.header.1
  have empty : run (scratchBag i slotLeast (K.map encodeTy) true) y = 0 := by
    obtain ⟨codes,none,read,_⟩ := rightSource.extras
    have nil : codes = [] := by cases codes <;> simp_all [Slots, NArgs.toList]
    rw [← rightCanonical.scratch true,read,nil]
    simp [numbersNumber]
  rw [exact_CanonicalEndpointEvaluation L _ _ _ _ w _ _ _ sourceLeast targetLeast]
  exact (exact_LabelGateEvaluation i slotLeast (K.map encodeTy) Q y x fields).1 ordinary empty

private theorem lowerAccepts (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (f : Head) (τ : Ty) (bs es : NArgs) (k w : Nat)
    (closed : DecisionSourceUniverse.Closed K) (iFit : ScalarFit i (scalar (fixed S K)))
    (wFit : ActualPackedWindow (fixed S K) W) (lFit : ActualLeastCalibration (fixed S K) L)
    (rank : Q.rank = headRank S K)
    (base : Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false)
    (left : InWindow S K (finiteC Γ) τ (.numbered f τ (k+1) bs es))
    (right : InWindow S K (finiteC Γ) τ (.numbered f τ k bs es)) :
    evaluate (atCanonicalEndpoints L (canonicalLower i (guardedChildLeast W L) (K.map encodeTy) Q))
      (pack (Γ.map encodeTy) ::ᵥ encodeTy τ ::ᵥ encodeTerm (.numbered f τ (k+1) bs es) ::ᵥ
        w ::ᵥ encodeTerm (.numbered f τ k bs es) ::ᵥ nil) = 1 := by
  let slotLeast := guardedChildLeast W L
  obtain ⟨s,sourceClass,sourceLeast⟩ := leastReport S K Γ L τ (.numbered f τ (k+1) bs es) closed lFit left
  obtain ⟨t,targetClass,targetLeast⟩ := leastReport S K Γ L τ (.numbered f τ k bs es) closed lFit right
  let x := sourceAddress Γ τ s
  let y := sourceAddress Γ τ t
  have leftSource := exact_NumberedSourceProfile S K Γ i W L f τ (k+1) bs es closed iFit wFit lFit left
  have rightSource := exact_NumberedSourceProfile S K Γ i W L f τ k bs es closed iFit wFit lFit right
  have leftCanonical := exact_NumberedPrimaryCoordinates S K Γ i W L f τ (k+1) bs es s
    closed iFit wFit lFit left sourceClass
  have rightCanonical := exact_NumberedPrimaryCoordinates S K Γ i W L f τ k bs es t
    closed iFit wFit lFit right targetClass
  have same := sameSourceBags S K Γ slotLeast i bs false _ _ leftSource.base rightSource.base
  have fields : SharedLabelFields i slotLeast (K.map encodeTy) Q y x := by
    constructor
    · rw [rank,← rightCanonical.rank,← leftCanonical.rank,rightSource.rank,leftSource.rank]
    · rw [base,← rightCanonical.coordinate false,← leftCanonical.coordinate false]
      exact same.2
    · rw [← rightCanonical.scratch false,← leftCanonical.scratch false]
      exact same.1
    · exact rightCanonical.numbered.symm.trans rightSource.header.2.1
  have numbered := leftCanonical.numbered.symm.trans leftSource.header.2.1
  have lower : run finiteLabelValue y < run finiteLabelValue x := by
    rw [← rightCanonical.label rightSource.header.2.1,← leftCanonical.label leftSource.header.2.1,
      rightSource.header.2.2,leftSource.header.2.2]
    exact Nat.lt_succ_self k
  have extra : run (scratchBag i slotLeast (K.map encodeTy) true) y =
      run (scratchBag i slotLeast (K.map encodeTy) true) x := by
    rw [← rightCanonical.scratch true,← leftCanonical.scratch true]
    exact (sameSourceBags S K Γ slotLeast i es true _ _ leftSource.extras rightSource.extras).1
  rw [exact_CanonicalEndpointEvaluation L _ _ _ _ w _ _ _ sourceLeast targetLeast]
  exact (exact_LabelGateEvaluation i slotLeast (K.map encodeTy) Q y x fields).2 numbered lower extra

private theorem sourceMark (S : Spine.Signature) (K : List Ty) (k : Nat) (q r : NTerm)
    (h : rootOn S K (.mark k) (encodeTerm q) (encodeTerm r) = true) :
    ∃ f bs, q = .ordinary f bs ∧ r = .numbered f f.result k bs .nil := by
  simp only [rootOn,between,exact_TermCodec.2.1,exact_RawRootWitnessCodec.2.1] at h
  cases q <;> simp only [rootBit,Bool.false_eq_true] at h
  · rename_i f bs
    exact ⟨f,bs,rfl,((exact_LiteralTermEquality _ r).mp h).symm⟩

private theorem sourceLower (S : Spine.Signature) (K : List Ty) (q r : NTerm)
    (h : rootOn S K .lower (encodeTerm q) (encodeTerm r) = true) :
    ∃ f τ k bs es, q = .numbered f τ (k+1) bs es ∧ r = .numbered f τ k bs es := by
  simp only [rootOn,between,exact_TermCodec.2.1,exact_RawRootWitnessCodec.2.1] at h
  cases q <;> simp only [rootBit,Bool.false_eq_true] at h
  · rename_i f τ k bs es
    cases k with
    | zero => cases h
    | succ k => exact ⟨f,τ,k,bs,es,rfl,((exact_LiteralTermEquality _ r).mp h).symm⟩

theorem exact_OriginalNumericLabelChecks : OriginalNumericLabelChecks := by
  intro S K cv tv i W L Q closed cFit tFit iFit wFit lFit rank base ctx ty q w r
  dsimp only
  intro raw scope
  constructor
  · intro active
    obtain ⟨payload,fields,envelope,rule,len⟩ := exact_LabelRootPayloads 0 1 ctx ty q w r active
    rcases fields with _ | ⟨k,tail⟩
    · cases len
    · have only : tail = [] := by simpa using len
      subst tail
      obtain ⟨Γ,τ,q₀,r₀,ctxEq,tyEq,qEq,rEq,qTyped,rTyped,accepted⟩ :=
        exact_TypedRawLabelEndpoints S K cv tv ctx ty q w r payload cFit tFit raw scope envelope
      have op : rootOn S K (.mark k) (encodeTerm q₀) (encodeTerm r₀) = true := by
        simp only [NumberedWindowConcreteCheckers.root,NumberedWindowRootDispatchAlgorithm.check,rule,
          Option.any_some,NumberedWindowRootDispatchAlgorithm.parts,NumberedWindowRootDispatchAlgorithm.fixed,
          exact_MarkRoot S K k,qEq,rEq] at accepted
        exact accepted
      obtain ⟨f,bs,rfl,rfl⟩ := sourceMark S K k q₀ r₀ op
      have result : f.result = τ := annotation qTyped.1
      subst τ
      rw [ctxEq,tyEq,qEq,rEq]
      exact markAccepts S K Γ i W L Q f bs k w closed iFit wFit lFit rank base qTyped rTyped
  · intro active
    obtain ⟨payload,fields,envelope,rule,len⟩ := exact_LabelRootPayloads 1 0 ctx ty q w r active
    have only : fields = [] := by simpa using len
    subst fields
    obtain ⟨Γ,τ,q₀,r₀,ctxEq,tyEq,qEq,rEq,qTyped,rTyped,accepted⟩ :=
      exact_TypedRawLabelEndpoints S K cv tv ctx ty q w r payload cFit tFit raw scope envelope
    have op : rootOn S K .lower (encodeTerm q₀) (encodeTerm r₀) = true := by
      simp only [NumberedWindowConcreteCheckers.root,NumberedWindowRootDispatchAlgorithm.check,rule,
        Option.any_some,NumberedWindowRootDispatchAlgorithm.parts,NumberedWindowRootDispatchAlgorithm.fixed,
        exact_LowerRoot S K,qEq,rEq] at accepted
      exact accepted
    obtain ⟨f,τ',k,bs,es,rfl,rfl⟩ := sourceLower S K q₀ r₀ op
    have result : τ' = τ := annotation qTyped.1
    subst τ'
    rw [ctxEq,tyEq,qEq,rEq]
    exact lowerAccepts S K Γ i W L Q f τ bs es k w closed iFit wFit lFit rank base qTyped rTyped

#print axioms exact_OriginalNumericLabelChecks

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationProofV1
