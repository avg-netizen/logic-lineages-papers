module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationMotiveProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationFixedProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

/-! Frozen b2cede9f82d6bf18a95ca052740712bdb62dcbc4fc8c86391266591880ef9cbd.
Construct the actual matched transition and the genuine terminal fixed point. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open NumberedWindowInternalSparseRawRunRootTapeProof (zeroNotOne rejectLeft)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consDestruction)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop tickStep)
open NumberedWindowInternalLiteralTickIterationFixedProof (exact_OpenTickIterationFixed)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (headerReject)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda statEndpointEqual)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consTape {T : Type} (a b : T) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → T) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem statPeelIterateEq : statPeelIterate = tickLoop statPeelStateStep := by
  have tapes : (![.projection 1] : Fin 1 → Program 3) = (fun _ => .projection 1) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [statPeelIterate,tickLoop,tickStep,tapes]

private theorem pairValue (p : Program 2) (state q r out : OTerm α)
    (cells : D B Γ (consGraph state q r)) (report : D B Γ (programGraph p out ![q,r])) :
    D B Γ (programGraph (onStatPair p) out ![state]) := by
  have reads := consDestruction state q r cells
  apply compositionValue p ![headCode,tailCode] out ![state] ![q,r] report
  exact fun i => Fin.cases (andL reads) (Fin.cases (andL (andR reads)) (fun j => Fin.elim0 j)) i

theorem exact_OpenStatPeelMatchedIntro : OpenStatPeelMatchedIntro := by
  intro B α Γ binder a b start next cells made
  let q := rawLambdaTerm binder a
  let r := rawLambdaTerm binder b
  let xs : Fin 2 → OTerm α := ![q,r]
  have qa := packedNode (body:=B) (Γ:=Γ) (literal 1 2) (numeral 2) [binder,a] (literalGraph 2 ![q])
  have rb := packedNode (body:=B) (Γ:=Γ) (literal 1 2) (numeral 2) [binder,b] (literalGraph 2 ![r])
  have eqBinder : D B Γ (programGraph (statEndpointEqual 0 0) (suc z) xs) := by
    apply compositionValue _ ![atEndpoint (field 0) 0,atEndpoint (field 0) 1]
      (suc z) xs ![binder,binder] (equalitySelf binder)
    exact fun i => Fin.cases (atEndpointValue _ 0 xs binder qa.2.1)
      (Fin.cases (atEndpointValue _ 1 xs binder rb.2.1) (fun j => Fin.elim0 j)) i
  have matched : D B Γ (Accepted statMatchingLambda q r) :=
    conjunctionAccept _ _ xs (atEndpointValue _ 0 xs (suc z) qa.1)
      (conjunctionAccept _ _ xs (atEndpointValue _ 1 xs (suc z) rb.1) eqBinder)
  have stripped : D B Γ (programGraph statPeeledChildren next xs) := by
    apply compositionValue consCode ![atEndpoint (field 1) 0,atEndpoint (field 1) 1]
      next xs ![a,b] (by simpa only [consGraph,consTape] using made)
    exact fun i => Fin.cases (atEndpointValue _ 0 xs a qa.2.2.1)
      (Fin.cases (atEndpointValue _ 1 xs b rb.2.2.1) (fun j => Fin.elim0 j)) i
  exact successorBranchIntro _ _ _ next z ![start]
    (normalizeAccept _ ![start] (pairValue _ start q r (suc z) cells matched))
    (pairValue _ start q r next cells stripped)

private theorem fixedFromReject (a b stop fuel : OTerm α)
    (cells : D B Γ (consGraph stop a b))
    (no : D B Γ (programGraph statMatchingLambda z ![a,b])) :
    D B Γ (programGraph statPeelIterate stop ![fuel,stop]) := by
  have bad := pairValue statMatchingLambda stop a b z cells no
  have fixed : D B Γ (unary statPeelStateStep stop stop) :=
    zeroBranchIntro (normalize (onStatPair statMatchingLambda)) (.projection 0)
      (onStatPair statPeeledChildren) stop ![stop]
      (normalizeReject _ ![stop] (zeroNotOne _ ![stop] bad)) (projectionValue 0 ![stop])
  rw [statPeelIterateEq]
  exact exact_OpenTickIterationFixed statPeelStateStep stop fuel fixed

private theorem rejectAtTag (tag : Nat) (different : tag ≠ 2) (fields : List (OTerm α)) (b : OTerm α) :
    D B Γ (programGraph statMatchingLambda z ![rawCons (numeral tag) (packedBody fields),b]) := by
  let a := rawCons (numeral tag) (packedBody fields)
  have head := andL (andR (canonicalCell (body:=B) (Γ:=Γ) (numeral tag) (packedBody fields)))
  have no := atEndpointValue (header 2 2) 0 ![a,b] z (headerReject tag 2 2 different a head)
  exact rejectLeft _ _ ![a,b] no

theorem exact_OpenStatPeelTerminalFixed : OpenStatPeelTerminalFixed := by
  intro Decl B α Γ a b stop fuel terminal cells
  apply exact_OpenStatTerminalAtoms Decl B α Γ a b
    (programGraph statPeelIterate stop ![fuel,stop]) terminal
  · intro β j Δ head stored stamp bs keep left right declared
    have old := rejectAtTag (B:=B) (Γ:=Δ) 4 (by decide) [head,bs] (b.relabel j)
    have bad : D B Δ (programGraph statMatchingLambda z ![a.relabel j,b.relabel j]) := by
      apply inputsTransport statMatchingLambda z ![markInput head bs,b.relabel j]
        ![a.relabel j,b.relabel j] _ old
      exact fun i => Fin.cases (left.map symm)
        (Fin.cases ⟨ID1Completion.InternalTagArithmeticSupportProof.refl (b.relabel j)⟩ (fun k => Fin.elim0 k)) i
    have c := renameInto cells j Δ keep
    rw [consGraphRename] at c
    rw [programRename,binaryInputsRename]
    exact fixedFromReject (a.relabel j) (b.relabel j) (stop.relabel j) (fuel.relabel j) c bad
  · intro β j Δ head stored low high bs es keep left right less
    have old := rejectAtTag (B:=B) (Γ:=Δ) 5 (by decide) [head,stored,high,bs,es] (b.relabel j)
    have bad : D B Δ (programGraph statMatchingLambda z ![a.relabel j,b.relabel j]) := by
      apply inputsTransport statMatchingLambda z ![labelOutput head stored high bs es,b.relabel j]
        ![a.relabel j,b.relabel j] _ old
      exact fun i => Fin.cases (left.map symm)
        (Fin.cases ⟨ID1Completion.InternalTagArithmeticSupportProof.refl (b.relabel j)⟩ (fun k => Fin.elim0 k)) i
    have c := renameInto cells j Δ keep
    rw [consGraphRename] at c
    rw [programRename,binaryInputsRename]
    exact fixedFromReject (a.relabel j) (b.relabel j) (stop.relabel j) (fuel.relabel j) c bad

#print axioms exact_OpenStatPeelMatchedIntro
#print axioms exact_OpenStatPeelTerminalFixed
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroRowsProofV1
