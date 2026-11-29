module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCopyChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowLiteralEqualityProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationGuardProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open ID1Completion.InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticCopyChecks (exact_ExactCopyRoot)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticMarkRootTargets (rootOn)
open NumberedWindowArithmeticPathCheckBits (between)
open NumberedWindowArithmeticRawWitnessCodeChecks (exact_RawRootWitnessCodec)
open NumberedWindowArithmeticScalarChecks (exact_LeastRepresentative)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowConstructorArgumentAddresses (Slots)
open NumberedWindowDomain (InWindow BaseTyped)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration packedLeast encodeState)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowLiteralEqualityProof (args)
open NumberedWindowNumberedDomainProof (ArgsGuard)
open NumberedWindowPreservationGuardProof (ordinaryParts consParts)
open NumberedWindowPrimary (Primary)
open NumberedWindowRawWitnessRootBits (rootBit precedesBit)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NTerm NArgs ownerCopies)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesInvariantProofV1
  (exact_OrdinaryPrimaryCoordinates exact_NumberedPrimaryCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint compareValues rankEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1 (exact_OrdinarySourceProfile exact_NumberedSourceProfile)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (atCanonicalEndpoints emptyScratchTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy testCopyBag)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceProofV1 (exact_CanonicalSelfCopiesLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1 (exact_CanonicalEndpointEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
  (exact_LabelRootPayloads exact_TypedRawLabelEndpoints)

private theorem endpoint (p : Program 1) (side : Fin 2) (tape : List.Vector Nat 2) :
    evaluate (atEndpoint p side) tape = run p (tape.get side) := by
  rw [atEndpoint,evaluate,vectorOne] <;> rfl

private theorem evaluateTwo (p a b : Program 2) (xs : List.Vector Nat 2) :
    evaluate (.composition p ![a,b]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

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
  simp only [Option.bind_some,least,encodeState]

private theorem allTyped {S K C} (qs : NArgs) {types : List Ty}
    (typed : BaseTyped C qs types) (guard : ArgsGuard S K qs) :
    ∀ q ∈ qs.toList, InWindow S K C q.type q := by
  cases qs with
  | nil => intro q accepted; cases accepted
  | cons q qs =>
    cases typed with
    | cons hq hs =>
      obtain ⟨g,gs⟩ := consParts guard
      intro a present
      have known : a ∈ q :: qs.toList := present
      rcases List.mem_cons.mp known with rfl | next
      · exact ⟨(annotation hq).symm ▸ hq,g⟩
      · exact allTyped qs hs gs a next
termination_by sizeOf qs

private theorem sourceCopy (S : Spine.Signature) (K : List Ty) (q r : NTerm)
    (good : rootOn S K .copy (encodeTerm q) (encodeTerm r) = true) :
    ∃ f g k bs es, q = .numbered f g.result (k+1) bs es ∧
      r = .ordinary g (ownerCopies f k bs es g.arguments) ∧ Spine.Precedes S f g := by
  simp only [rootOn,between,exact_TermCodec.2.1,exact_RawRootWitnessCodec.2.1] at good
  cases q <;> simp only [rootBit,Bool.false_eq_true] at good
  rename_i f τ k bs es
  cases k with
  | zero => cases good
  | succ j =>
    cases r <;> simp only [rootBit,Bool.false_eq_true] at good
    rename_i g copied
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨result,before⟩,_⟩,same⟩ := good
    have exactArgs := (args (ownerCopies f j bs es g.arguments) copied).mp same
    have rank : Spine.Precedes S f g := by
      cases first : Spine.classRank S f <;> cases next : Spine.classRank S g <;>
        simp_all [precedesBit,Spine.Precedes]
    exact ⟨f,g,j,bs,es,by rw [result],by rw [exactArgs],rank⟩

private theorem copyAccepts (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (f g : Head) (k w : Nat) (bs es : NArgs)
    (closed : DecisionSourceUniverse.Closed K) (iFit : ScalarFit i (scalar (fixed S K)))
    (wFit : ActualPackedWindow (fixed S K) W) (lFit : ActualLeastCalibration (fixed S K) L)
    (rank : Q.rank = headRank S K)
    (base : Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false)
    (precedes : Spine.Precedes S f g)
    (old : InWindow S K (finiteC Γ) g.result (.numbered f g.result (k+1) bs es))
    (new : InWindow S K (finiteC Γ) g.result (.ordinary g (ownerCopies f k bs es g.arguments))) :
    evaluate (atCanonicalEndpoints L (canonicalCopy i (guardedChildLeast W L) (K.map encodeTy) Q))
      (pack (Γ.map encodeTy) ::ᵥ encodeTy g.result ::ᵥ encodeTerm (.numbered f g.result (k+1) bs es) ::ᵥ
        w ::ᵥ encodeTerm (.ordinary g (ownerCopies f k bs es g.arguments)) ::ᵥ nil) = 1 := by
  let copies := ownerCopies f k bs es g.arguments
  let G := guardedChildLeast W L
  let types := K.map encodeTy
  obtain ⟨s,sourceClass,sourceLeast⟩ :=
    leastReport S K Γ L g.result (.numbered f g.result (k+1) bs es) closed lFit old
  obtain ⟨t,targetClass,targetLeast⟩ := leastReport S K Γ L g.result (.ordinary g copies) closed lFit new
  let x := sourceAddress Γ g.result s
  let y := sourceAddress Γ g.result t
  let xs : List.Vector Nat 2 := y ::ᵥ x ::ᵥ nil
  have left := exact_NumberedSourceProfile S K Γ i W L f g.result (k+1) bs es closed iFit wFit lFit old
  have right := exact_OrdinarySourceProfile S K Γ i W L g copies closed iFit wFit lFit new
  have lx := exact_NumberedPrimaryCoordinates S K Γ i W L f g.result (k+1) bs es s
    closed iFit wFit lFit old sourceClass
  have ry := exact_OrdinaryPrimaryCoordinates S K Γ i W L g copies t closed iFit wFit lFit new targetClass
  obtain ⟨m,n,sourceRank,targetRank,small⟩ := precedes
  have ranks : evaluate (rankEarlier Q) xs = 1 := by
    rw [rankEarlier,compareValues,evaluateTwo,endpoint,endpoint,exactLessThanEvaluation]
    change (if run Q.rank y < run Q.rank x then 1 else 0) = 1
    rw [rank,← ry.rank,← lx.rank,right.rank,left.rank,sourceRank,targetRank]
    exact if_pos small
  have head : evaluate (atEndpoint constructorHead 0) xs = 1 := by
    rw [endpoint]
    change evaluate constructorHead (y ::ᵥ nil) = 1
    have no := ry.numbered.symm.trans right.header.2
    have yes := ry.ordinary.symm.trans right.header.1
    rw [constructorHead,evalBranch]
    change evaluate numberedHeader (y ::ᵥ nil) = 0 at no
    rw [if_pos no]
    exact yes
  have empty : evaluate (atEndpoint (emptyScratchTest (scratchBag i G types true)) 0) xs = 1 := by
    obtain ⟨codes,none,read,_⟩ := right.extras
    have noCodes : codes = [] := by cases codes <;> simp_all [Slots,NArgs.toList]
    have zero : run (scratchBag i G types true) y = 0 := by
      rw [← ry.scratch true,read,noCodes]
      simp [numbersNumber]
    rw [endpoint]
    change evaluate (emptyScratchTest (scratchBag i G types true)) (y ::ᵥ nil) = 1
    rw [emptyScratchTest,evaluate,vectorTwo]
    change evaluate ID1Completion.InternalEqualityTest.equalityTest
      (run (scratchBag i G types true) y ::ᵥ 0 ::ᵥ nil) = 1
    rw [zero,exactEqualityEvaluation] <;> rfl
  have copied : evaluate (testCopyBag i G types Q) xs = 1 := by
    obtain ⟨codes,slots,scratch,_⟩ := right.base
    have hargs := ordinaryParts new
    have checked := exact_CanonicalSelfCopiesLower S K Γ i W L Q f g.result k bs es g.arguments s codes
      closed iFit wFit lFit rank base old sourceClass (allTyped copies hargs.1 hargs.2.2) slots
    rw [testCopyBag,evaluateTwo,endpoint]
    change evaluate _ (run (scratchBag i G types false) y ::ᵥ x ::ᵥ nil) = 1
    rw [← ry.scratch false,scratch]
    exact checked
  rw [exact_CanonicalEndpointEvaluation L _ _ _ _ w _ _ _ sourceLeast targetLeast]
  change evaluate (canonicalCopy i G types Q) xs = 1
  simp [canonicalCopy,conjunctionEvaluation,ranks,head,empty,copied]

theorem exact_OriginalNumericCopyCheck : OriginalNumericCopyCheck := by
  intro S K cv tv i W L Q closed cFit tFit iFit wFit lFit rank base ctx ty q w r
  dsimp only
  intro raw scope active
  obtain ⟨payload,fields,envelope,rule,len⟩ := exact_LabelRootPayloads 3 0 ctx ty q w r active
  have only : fields = [] := by simpa using len
  subst fields
  obtain ⟨Γ,τ,q₀,r₀,ctxEq,tyEq,qEq,rEq,qTyped,rTyped,accepted⟩ :=
    exact_TypedRawLabelEndpoints S K cv tv ctx ty q w r payload cFit tFit raw scope envelope
  have original : rootOn S K .copy (encodeTerm q₀) (encodeTerm r₀) = true := by
    simp only [NumberedWindowConcreteCheckers.root,NumberedWindowRootDispatchAlgorithm.check,rule,
      Option.any_some,NumberedWindowRootDispatchAlgorithm.parts,NumberedWindowRootDispatchAlgorithm.fixed,
      qEq,rEq] at accepted
    rw [← exact_ExactCopyRoot S K]
    exact accepted
  obtain ⟨f,g,k,bs,es,rfl,rfl,before⟩ := sourceCopy S K q₀ r₀ original
  have typed : g.result = τ := annotation qTyped.1
  subst τ
  rw [ctxEq,tyEq,qEq,rEq]
  exact copyAccepts S K Γ i W L Q f g k w bs es closed iFit wFit lFit rank base before qTyped rTyped

#print axioms exact_OriginalNumericCopyCheck

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationProofV1
