module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxPartsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport outputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (eqn emb bindEmbedding varBind sucSubst zSubst sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt layout)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxPartsProof (exact_OpenUnitAuxSyntaxParts)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
  (headersCases exact_OpenShapeFrontSyntax exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftLeafProofV1 (exact_MatrixZeroShiftNonAux)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

attribute [local irreducible] programGraph

private theorem identitySubst {α β : Type} (V TV : Program 1) (raw : OTerm α) (ts : α → OTerm β) :
    (shiftIdentityAt V TV raw).subst (fun a => emb (ts a)) =
      shiftIdentityAt V TV (raw.subst ts) := by
  simp only [shiftIdentityAt,impSubst,unarySubst,zeroShiftRaw,graph3,programSubst,consTermSubst,
    emptySubst,sucSubst,zSubst]

private theorem identityRename {α β : Type} (V TV : Program 1) (raw : OTerm α) (j : α → β) :
    (shiftIdentityAt V TV raw).relabel j = shiftIdentityAt V TV (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (shiftIdentityAt V TV raw).subst (fun a => emb (.var (j a))) = _
  rw [identitySubst]
  simp only [← termRelabelAsSubst]

private theorem identityBelowRename {α β : Type} (V TV : Program 1) (raw : OTerm α) (j : α → β) :
    (shiftIdentityBelow V TV raw).relabel j = shiftIdentityBelow V TV (raw.relabel j) := by
  unfold shiftIdentityBelow
  rw [belowRename]
  unfold shiftIdentityPredicate
  rw [identityRename]
  rfl

private theorem identityInstantiate {α : Type} (V TV : Program 1) (raw : OTerm α) :
    instantiate (shiftIdentityPredicate V TV) (emb raw) = shiftIdentityAt V TV raw := by
  rw [shiftIdentityPredicate,instantiate,bindEmbedding,identitySubst]
  simp only [varBind]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem earlierIdentity (V TV : Program 1) (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw)) (all : D B Γ (shiftIdentityBelow V TV raw))
    (childOK : D B Γ (unary (unitAuxSyntax (zeroShiftSyntax V TV) TV) (suc z) child)) :
    D B Γ (zeroShiftRaw child) := by
  obtain ⟨prior⟩ := all
  obtain ⟨less⟩ := smaller
  obtain ⟨accepted⟩ := childOK
  have point := Derivation.universalElimination (emb child) prior
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (shiftIdentityPredicate V TV)) (emb child)) at point
  rw [belowElimSyntax,identityInstantiate] at point
  exact ⟨Derivation.implicationElimination (Derivation.implicationElimination point less) accepted⟩

private theorem retapeZero (source target : OTerm α)
    (equal : D B Γ (eqn source target)) (known : D B Γ (zeroShiftRaw source)) :
    D B Γ (zeroShiftRaw target) := by
  have graph : D B Γ (programGraph matrixShiftValue (suc source) ![z,z,source]) := known
  have moved : D B Γ (programGraph matrixShiftValue (suc source) ![z,z,target]) := by
    unfold programGraph at graph ⊢
    apply graphInputTransport B α 3 Γ _ (suc source) ![z,z,source] ![z,z,target] _ graph
    intro i
    rw [onEquality]
    exact Fin.cases ⟨refl z⟩ (Fin.cases ⟨refl z⟩ (Fin.cases equal (fun j => Fin.elim0 j))) i
  exact outputTransport matrixShiftValue (suc source) (suc target) ![z,z,target] (equal.map congSuc) moved

private theorem zeroAtShape (V TV : Program 1) (tag arity : Nat) (fields : List (OTerm α))
    (raw : OTerm α) (listed : (tag,arity) ∈ layout) (len : fields.length = arity)
    (earlier : D B Γ (shiftIdentityBelow V TV raw))
    (accepted : D B Γ (unary (unitAuxSyntax (zeroShiftSyntax V TV) TV) (suc z) raw))
    (shape : D B Γ (eqn raw (rawCons (numeral tag) (packedBody fields)))) :
    D B Γ (zeroShiftRaw raw) := by
  let Va := unitAuxSyntax (zeroShiftSyntax V TV) TV
  let code := rawCons (numeral tag) (packedBody fields)
  have typed := headTransport Va (suc z) raw code Fin.elim0 shape accepted
  apply retapeZero code raw (shape.map symm)
  by_cases h : tag = 6
  · subst tag
    have a : arity = 4 := by simpa [layout] using listed
    rw [a] at len
    rcases fields with _ | ⟨dom,_ | ⟨cod,_ | ⟨fn,_ | ⟨arg,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    have kids := exact_OpenUnitAuxSyntaxParts (zeroShiftSyntax V TV) TV B α Γ dom cod fn arg typed
    obtain ⟨equal⟩ := shape
    obtain ⟨fnBound⟩ := exact_CancellationFieldRank (B := B) (Γ := Γ) 6 fn [dom,cod,fn,arg] (by simp)
    obtain ⟨argBound⟩ := exact_CancellationFieldRank (B := B) (Γ := Γ) 6 arg [dom,cod,fn,arg] (by simp)
    have f := earlierIdentity V TV raw fn ⟨orderRight fn (symm equal) fnBound⟩ earlier kids.1
    have u := earlierIdentity V TV raw arg ⟨orderRight arg (symm equal) argBound⟩ earlier kids.2
    exact exact_MatrixProjectedApplication matrixShiftBound B α Γ z z dom cod fn arg fn arg f u
  · exact exact_MatrixZeroShiftNonAux V TV tag arity fields listed len h typed

private theorem headered (V TV : Program 1) :
    HeaderedSyntaxLeaf (unitAuxSyntax (zeroShiftSyntax V TV) TV) :=
  exact_UnitAuxSyntaxHeaders (zeroShiftSyntax V TV) TV
    (exact_OpenShapeFrontSyntax TV (boundSyntax TV (zeroShiftGuard V)))

set_option maxHeartbeats 570000 in
private theorem identityStep (V TV : Program 1) (raw : OTerm α)
    (earlier : D B Γ (shiftIdentityBelow V TV raw)) : D B Γ (shiftIdentityAt V TV raw) := by
  let Va := unitAuxSyntax (zeroShiftSyntax V TV) TV
  let A := unary Va (suc z) raw
  let Δ := A :: Γ
  let goal := zeroShiftRaw raw
  have typed : D B Δ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply headersCases layout raw goal (headered V TV B α Δ raw typed)
  intro tag arity listed
  let H := headerAt tag arity raw
  apply exact_OpenCoverHeaderFields tag arity B α (H :: Δ) raw goal
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro β j Θ fields stay len _ shape
  have previous := renameInto (withHyp (withHyp earlier A) H) j Θ stay
  rw [identityBelowRename] at previous
  have live := renameInto (withHyp typed H) j Θ stay
  simp only [A,unaryRename,sucRelabel,zRelabel] at live
  simp only [goal,zeroShiftRaw,graph3Rename,sucRelabel,zRelabel]
  exact zeroAtShape V TV tag arity fields (raw.relabel j) listed len previous live shape

theorem exact_OpenRawZeroShift (V TV : Program 1) (raw : OTerm α)
    (typed : D B Γ (unary (unitAuxSyntax (zeroShiftSyntax V TV) TV) (suc z) raw)) :
    D B Γ (zeroShiftRaw raw) := by
  let theta := shiftIdentityPredicate V TV (α := α)
  have stage : D B (below (lift theta) (.var (.inr 0)) :: Γ.map weaken) theta := by
    change D B
      (below (lift (shiftIdentityPredicate V TV (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (shiftIdentityAt V TV (.var (.inr 0)))
    have lifted :
        lift (shiftIdentityPredicate V TV (α := α)) = shiftIdentityPredicate V TV (α := α ⊕ Fin 1) := by
      unfold lift shiftIdentityPredicate
      rw [identityRename]
      rfl
    rw [lifted]
    exact identityStep V TV (.var (Sum.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨all⟩ := strongInduction theta stage
  obtain ⟨live⟩ := typed
  have chosen := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (shiftIdentityPredicate V TV) (emb raw)) at chosen
  rw [identityInstantiate] at chosen
  exact ⟨Derivation.implicationElimination chosen live⟩

theorem exact_OpenUnitZeroShift : OpenUnitZeroShift := by
  intro V TV B α Γ raw Va typed
  exact (exact_OpenInstalledMatrixShiftReport Va (headered V TV) B α Γ raw z (suc raw) typed).2
    (exact_OpenRawZeroShift V TV raw typed)

#print axioms exact_OpenRawZeroShift
#print axioms exact_OpenUnitZeroShift

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
