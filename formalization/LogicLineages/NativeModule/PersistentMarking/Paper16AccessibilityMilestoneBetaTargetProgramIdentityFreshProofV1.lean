module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIdentityFreshTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarSelfProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIdentityFreshProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (equalEqn outputTransport programRename)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress alignSource)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralFiniteScalarSelfProof (exact_OpenLiteralFiniteScalarSelf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename atomRename')
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1 (exact_FreshSourceApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1 (exact_AtomicSingletonRuns)
open Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1 (exact_ParsedBetaOperandReports)
open Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1 (exact_TypedSingletonTargetAtApplication)
open Paper16AccessibilityMilestoneBetaTargetProgramIdentityFreshTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem arrowParts (d e ty result : OTerm α)
    (parsed : D B Γ (eqn result (rawCons d e))) (literal : D B Γ (eqn result (rawCons ty ty))) :
    D B Γ (eqn d ty) ∧ D B Γ (eqn e ty) := by
  have fromParsed := outputTransport fieldCons (rawCons d e) result ![d,e]
    (parsed.map symm) (consGraph d e)
  have fromLiteral := outputTransport fieldCons (rawCons ty ty) result ![ty,ty]
    (literal.map symm) (consGraph ty ty)
  obtain ⟨p⟩ := fromParsed
  obtain ⟨l⟩ := fromLiteral
  have pair := closedApply (exact_OpenFieldConsInjective B α result d e ty ty)
    ⟨Derivation.conjunctionIntroduction p l⟩
  simp only [equalEqn] at pair
  obtain ⟨same⟩ := pair
  exact ⟨⟨Derivation.conjunctionLeft same⟩,⟨Derivation.conjunctionRight same⟩⟩

private theorem identityBinder (fn ty d body : OTerm α)
    (shape : D B Γ (eqn fn (rawLambdaTerm ty body))) (same : D B Γ (eqn ty d)) :
    D B Γ (eqn fn (rawLambdaTerm d body)) := by
  let tail := rawCons body z
  let tag : OTerm α := numeral 2
  have fields := exact_OpenStrictArrowRetape ty tail d tail same ⟨refl tail⟩
  obtain ⟨lam⟩ := exact_OpenStrictArrowRetape tag (rawCons ty tail) tag (rawCons d tail) ⟨refl tag⟩ fields
  obtain ⟨old⟩ := shape
  exact ⟨trans old lam⟩

set_option maxHeartbeats 850000 in
theorem exact_IdentityFreshTarget : IdentityFreshTarget := by
  intro S K W A s X base H seed T V baseM leaves other Tg Va U C Q Base E L₀ rawEq leastEq scalarEq
    endpoints stable selected ranks closed guard c σ α Γ x ctx rawTy goal typed identity bodyOK finish
  let B := sourceBody A.presentation c
  apply exact_FreshSourceApplication A c guard σ σ α Γ x goal typed
  intro β j Δ u t keep _ carrier free app
  have accepted : D B Δ (programGraph (windowApp A) (suc z) ![x.relabel j,u,t]) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  apply exact_OpenLiteralApplicationRows A.scalar A.least (x.relabel j) u t (goal.relabel j) accepted
  intro γ n Θ scope result dom cod fn arg _ stay scalarX scalarU parsed _ _
  let m := n ∘ j
  let x' := x.relabel m
  let u' := u.relabel n
  let t' := t.relabel n
  let ty := rawTy.relabel m
  let body := boundTerm ty z
  let rawFn := rawLambdaTerm ty body
  have saved (p : Formula α) (inContext : p ∈ Γ) : p.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep p inContext)
  have literal : D B Θ (eqn x' (addressTerm (ctx.relabel m) (rawCons ty ty) rawFn)) := by
    simpa only [x',rawFn,body,ty,eqnRelabel,renameAddress,rawConsRename,rawLambdaTermRename,boundTermRename,zRelabel]
      using renameInto identity m Θ saved
  have parsedHere := exact_ParsedBetaOperandReports B γ Θ x' u' scope result dom cod fn arg
    (by simpa only [x',m,Term.relabel_relabel] using parsed)
  obtain ⟨_,resultEq,fnEq⟩ := alignSource x' (ctx.relabel m) (rawCons ty ty) rawFn scope result fn
    literal parsedHere.functionAddress
  obtain ⟨domEq,codEq⟩ := arrowParts dom cod ty result parsedHere.functionType resultEq
  have lambda := identityBinder fn ty dom body fnEq (domEq.map symm)
  obtain ⟨left⟩ := domEq
  obtain ⟨right⟩ := codEq
  have domCod : D B Θ (eqn dom cod) := ⟨trans left (symm right)⟩
  have argumentScalar := scalarU
  rw [scalarEq] at argumentScalar
  obtain ⟨_,_,argWindow,_,_⟩ := exact_OpenLiteralFiniteScalarSelf A.contextGuard A.typeGuard Q A.least
    (finiteCodes W) u' scope dom arg parsedHere.argumentAddress argumentScalar
  have outputWindow := strictWindowTypeMove Q scope dom cod arg domCod argWindow
  have memo := ((exact_OpenJoinedAuxiliaryWindow s base Tg V A.typeGuard baseM scope dom arg).1 argWindow).2
  obtain ⟨obs⟩ := exact_OpenCoveredMemoObservations C s base Tg Va scope dom arg memo
  have checkedBody : D B Θ (unary Va (suc z) body) := by
    simpa only [body,ty,unaryRename,sucRelabel,zRelabel,boundTermRename] using renameInto bodyOK m Θ saved
  have singleton := (exact_AtomicSingletonRuns Va H seed B γ Θ arg ty z
    ⟨Derivation.conjunctionRight obs⟩).2.2.1 checkedBody
  have appHere : D B Θ (accepts (windowApp A) x' u' t') := by
    simpa only [exact_OriginalApplicationAcceptedGraph,x',u',t',m,programRename,tripleInputsRename,
      sucRelabel,zRelabel,Term.relabel_relabel] using renameInto app n Θ stay
  apply exact_TypedSingletonTargetAtApplication S K W A s X base U T V baseM leaves other rawEq leastEq
    scalarEq endpoints stable selected ranks closed c γ Θ x' u' t' scope result dom cod fn arg body arg
    ((goal.relabel j).relabel n) appHere
    (by simpa only [x',u',m,Term.relabel_relabel] using parsed)
    (by simpa only [x',m,Term.relabel_relabel] using scalarX) scalarU lambda singleton outputWindow
  intro δ k Ξ w retain target
  let p := k ∘ n
  let full := p ∘ j
  have stayP (f : Formula β) (hf : f ∈ Δ) : f.relabel p ∈ Ξ := by
    simpa only [p,formulaRelabelComposition] using retain _ (stay f hf)
  have keepFull (f : Formula α) (hf : f ∈ Γ) : f.relabel full ∈ Ξ := by
    simpa only [full,formulaRelabelComposition] using stayP _ (keep f hf)
  have carried := renameInto carrier p Ξ stayP
  rw [carrierOn,carrierRename] at carried
  have freed := renameInto free p Ξ stayP
  rw [atomRename'] at freed
  have finished := finish δ full Ξ (u.relabel p) w keepFull carried freed
    (by simpa only [x',u',m,p,full,Term.relabel_relabel,Function.comp_assoc] using target)
  simpa only [full,p,formulaRelabelComposition,Function.comp_assoc] using finished

#print axioms exact_IdentityFreshTarget

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIdentityFreshProofV1

