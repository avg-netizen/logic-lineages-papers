module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Frozen target SHA-256 112acc69e97db9877876d007bd3dba4bce90d557c18bb1057e59a6ddb418a68d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (packedBody rawConsRename packedBodyRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted atEndpoint)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statEndpointEqual statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lambdaHeader (q : OTerm α) (goal : Formula α)
    (hit : D B Γ (unary (header 2 2) (suc z) q))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (binder body : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (q.relabel j) (rawLambdaTerm binder body)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![z,q,z]
  have root : D B Γ (programGraph (guard 2 2) (suc z) xs) := by
    apply compositionValue (nodeGood (literal 1 2) 2) ![.projection 1] (suc z) xs ![q] hit
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply exact_OpenLiteralRootPayload 2 2 z q z goal root
  intro β j Δ fs keep len eq _
  rcases fs with _ | ⟨binder,_ | ⟨body,_ | ⟨excess,tail⟩⟩⟩ <;> simp at len
  exact use β j Δ binder body keep eq

private theorem binderField (x d body : OTerm α)
    (shape : D B Γ (eqn x (rawLambdaTerm d body))) :
    D B Γ (unary (field 0) d x) := by
  let node := rawLambdaTerm d body
  have selected := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2) [d,body]
    (literalGraph 2 ![node])).2.1
  exact exchangeImageUnaryTape (field 0) node x d (shape.map symm) selected

set_option maxHeartbeats 650000 in
theorem exact_OpenStatMatchingLambda : OpenStatMatchingLambda := by
  intro B α Γ q r goal accepted use
  let xs : Fin 2 → OTerm α := ![q,r]
  have top := conjunctionRecover (atEndpoint (header 2 2) 0) _ xs accepted
  have other := conjunctionRecover (atEndpoint (header 2 2) 1) (statEndpointEqual 0 0) xs (andR top)
  have left := atEndpointRecover (header 2 2) 0 xs (suc z) (andL top)
  have right := atEndpointRecover (header 2 2) 1 xs (suc z) (andL other)
  apply lambdaHeader q goal left
  intro β j Δ d a keep source
  have rHeader := moveReport j Δ keep (header 2 2) (suc z) r right
  simp only [sucRelabel,zRelabel] at rHeader
  apply lambdaHeader (r.relabel j) (goal.relabel j) rHeader
  intro γ k Ω t b stay dest
  let ren := k ∘ j
  let q' := q.relabel ren
  let r' := r.relabel ren
  let dom := d.relabel k
  let a' := a.relabel k
  let tape : Fin 2 → OTerm γ := ![q',r']
  have both (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
  have lhs := renameInto source k Ω stay
  have qPack : D B Ω (eqn q' (rawLambdaTerm dom a')) := by
    simpa only [q',a',dom,ren,eqnRelabel,rawLambdaTerm,rawConsRename,packedBodyRename,numeralRename,
      Term.relabel_relabel,List.map_cons,List.map_nil] using lhs
  have rPack : D B Ω (eqn r' (rawLambdaTerm t b)) := by
    simpa only [r',ren,Term.relabel_relabel] using dest
  have hit := renameInto (andR other) ren Ω both
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel,xs] at hit
  have same : D B Ω (eqn dom t) := by
    apply equalityOfAcceptance dom t
    apply compositionRecover equalityTest ![atEndpoint (field 0) 0,atEndpoint (field 0) 1]
      (suc z) tape ![dom,t] hit
    exact fun i => Fin.cases (atEndpointValue (field 0) 0 tape dom (binderField q' dom a' qPack))
      (Fin.cases (atEndpointValue (field 0) 1 tape t (binderField r' t b rPack)) (fun e => Fin.elim0 e)) i
  have packed := exact_PackedEndpointCongruence B γ Ω 2 [t,b] [dom,b]
    (.cons (same.map symm) (.cons ⟨refl b⟩ .nil))
  obtain ⟨shape⟩ := rPack
  obtain ⟨p⟩ := packed
  have done := use γ ren Ω dom a' b both qPack ⟨ID1Completion.InternalTagArithmeticSupportProof.trans shape p⟩
  simpa only [ren,formulaRelabelComposition] using done

#print axioms exact_OpenStatMatchingLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelProofV1
