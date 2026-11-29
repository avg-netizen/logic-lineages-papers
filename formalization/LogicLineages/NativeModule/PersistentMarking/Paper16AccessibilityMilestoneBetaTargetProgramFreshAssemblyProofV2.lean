module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarSelfProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralFiniteScalarSelfProof (exact_OpenLiteralFiniteScalarSelf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename atomRename')
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneLambdaShapeProofV2 (exact_NonNeutralLambdaShapeFromCases)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshProofV1 (exact_FreshSourceApplication)
open Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1 (exact_ParsedBetaOperandReports)
open Paper16AccessibilityMilestoneBetaTargetProgramTypedInstanceProofV1 (exact_TypedSingletonTargetAtApplication)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2

attribute [local irreducible] programGraph

private theorem extend {α β γ : Type} {Γ : List (Formula α)}
    {Δ : List (Formula β)} {Θ : List (Formula γ)} {j : α → β} {k : β → γ}
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Θ) :
    ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
  intro f mem
  simpa only [formulaRelabelComposition] using stay _ (keep f mem)

private theorem rawReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    {x ctx ty q : OTerm α} (h : D B Γ (addressReport x ctx ty q)) :
    D B Γ (unary rawLeast q x) := by
  obtain ⟨p⟩ := h
  exact ⟨Derivation.conjunctionRight
    (Derivation.conjunctionRight (Derivation.conjunctionRight p))⟩

set_option maxHeartbeats 950000 in
theorem exact_SearchedVariableTargetFromRaw : SearchedVariableTargetFromRaw := by
  intro S K W A s X base U T V baseM leaves other Tg Va C Q Base E L₀
    rawEq leastEq scalarEq endpoints stable selected ranks closed guard instantiate c shapes
    σ τ α Γ x goal carrierX typed notNeutral finish
  let B := sourceBody A.presentation c
  apply exact_FreshSourceApplication A c guard σ τ α Γ x goal typed
  intro β j Δ u t keep _ carrierU freeU app
  have accepted : D B Δ (programGraph (windowApp A) (suc z) ![x.relabel j,u,t]) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  apply exact_OpenLiteralApplicationRows A.scalar A.least (x.relabel j) u t (goal.relabel j) accepted
  intro γ k Θ ctx result dom cod fn arg _ stay scalarX scalarU parsed _ _
  let j₁ := k ∘ j
  let x₁ := x.relabel j₁
  let u₁ := u.relabel k
  let t₁ := t.relabel k
  have heldX := renameInto carrierX j₁ Θ (extend keep stay)
  rw [carrierOn,carrierRename] at heldX
  have nn₁ := renameInto notNeutral j₁ Θ (extend keep stay)
  change D B Θ (((NumberedWindowInternalNeutralFactsTargets.atom
    NumberedWindowInternalLiteralNeutralAtomProof.neutralSource x).relabel j₁).not) at nn₁
  rw [atomRename'] at nn₁
  apply exact_NonNeutralLambdaShapeFromCases S K W A c Q shapes γ Θ x₁
    ((goal.relabel j).relabel k) heldX nn₁
  intro δ h Ξ sc st raw bind body retain addrF _ _ _ lambda
  let n := h ∘ k
  let m := n ∘ j
  let x₂ := x.relabel m
  let u₂ := u.relabel n
  let t₂ := t.relabel n
  let ctx₂ := ctx.relabel h
  let res₂ := result.relabel h
  let dom₂ := dom.relabel h
  let cod₂ := cod.relabel h
  let fn₂ := fn.relabel h
  let arg₂ := arg.relabel h
  have parsed₂ : D B Ξ (parsedApplicationInputs x₂ u₂ ctx₂ res₂ dom₂ cod₂ fn₂ arg₂) := by
    simpa only [x₂,u₂,m,n,ctx₂,res₂,dom₂,cod₂,fn₂,arg₂,inputsRename,Term.relabel_relabel,
      Function.comp_assoc] using renameInto parsed h Ξ retain
  have operands := exact_ParsedBetaOperandReports B δ Ξ x₂ u₂ ctx₂ res₂ dom₂ cod₂ fn₂ arg₂ parsed₂
  have rawAt : D B Ξ (unary rawLeast raw x₂) := by
    simpa only [x₁,x₂,j₁,m,n,Term.relabel_relabel,Function.comp_assoc] using rawReport addrF
  obtain ⟨same⟩ := valueUnique rawLeast fn₂ raw ![x₂] (rawReport operands.functionAddress) rawAt
  obtain ⟨packed⟩ := lambda
  have lam₂ : D B Ξ (eqn fn₂ (rawLambdaTerm bind body)) := ⟨trans same packed⟩
  have xScalar : D B Ξ (unary A.scalar (suc z) x₂) := by
    simpa only [x₂,m,n,unaryRename,sucRelabel,zRelabel,Term.relabel_relabel,Function.comp_assoc]
      using renameInto scalarX h Ξ retain
  have uScalar : D B Ξ (unary A.scalar (suc z) u₂) := by
    simpa only [u₂,n,unaryRename,sucRelabel,zRelabel,Term.relabel_relabel]
      using renameInto scalarU h Ξ retain
  have finX := xScalar
  have finU := uScalar
  rw [scalarEq] at finX finU
  obtain ⟨_,_,winX,_,_⟩ := exact_OpenLiteralFiniteScalarSelf A.contextGuard A.typeGuard Q A.least
    (finiteCodes W) x₂ ctx₂ res₂ fn₂ operands.functionAddress finX
  obtain ⟨_,_,winU,_,_⟩ := exact_OpenLiteralFiniteScalarSelf A.contextGuard A.typeGuard Q A.least
    (finiteCodes W) u₂ ctx₂ dom₂ arg₂ operands.argumentAddress finU
  have free₂ := renameInto freeU n Ξ (extend stay retain)
  rw [atomRename'] at free₂
  apply instantiate B δ Ξ u₂ ctx₂ res₂ dom₂ cod₂ fn₂ arg₂ bind body
    (((goal.relabel j).relabel k).relabel h)
    operands.argumentAddress free₂ operands.functionType lam₂ winX winU
  intro ε q Ω r preserve correct computed resultWindow
  let n₃ := q ∘ n
  let m₃ := n₃ ∘ j
  let x₃ := x.relabel m₃
  let u₃ := u.relabel n₃
  let t₃ := t.relabel n₃
  have app₃ : D B Ω (accepts (windowApp A) x₃ u₃ t₃) := by
    rw [exact_OriginalApplicationAcceptedGraph]
    simpa only [x₃,u₃,t₃,m₃,n₃,programRename,tripleInputsRename,sucRelabel,zRelabel,
      Term.relabel_relabel,Function.comp_assoc] using
        renameInto accepted n₃ Ω (extend (extend stay retain) preserve)
  have parsed₃ : D B Ω (parsedApplicationInputs x₃ u₃ (ctx₂.relabel q) (res₂.relabel q)
    (dom₂.relabel q) (cod₂.relabel q) (fn₂.relabel q) (arg₂.relabel q)) := by
    simpa only [x₃,u₃,x₂,u₂,m₃,n₃,m,inputsRename,Term.relabel_relabel,Function.comp_assoc]
      using renameInto parsed₂ q Ω preserve
  have xScalar₃ : D B Ω (unary A.scalar (suc z) x₃) := by
    simpa only [x₃,x₂,m₃,n₃,m,unaryRename,sucRelabel,zRelabel,Term.relabel_relabel,Function.comp_assoc]
      using renameInto xScalar q Ω preserve
  have uScalar₃ : D B Ω (unary A.scalar (suc z) u₃) := by
    simpa only [u₃,u₂,n₃,unaryRename,sucRelabel,zRelabel,Term.relabel_relabel]
      using renameInto uScalar q Ω preserve
  apply exact_TypedSingletonTargetAtApplication S K W A s X base U T V baseM leaves other
    rawEq leastEq scalarEq endpoints stable selected ranks closed c ε Ω x₃ u₃ t₃ (ctx₂.relabel q)
    (res₂.relabel q) (dom₂.relabel q) (cod₂.relabel q) (fn₂.relabel q) (arg₂.relabel q)
    (body.relabel q) r ((((goal.relabel j).relabel k).relabel h).relabel q)
    app₃ parsed₃ xScalar₃ uScalar₃ correct computed resultWindow
  intro ζ e Ω₁ w hold target
  let scope := e ∘ n₃
  let total := scope ∘ j
  have stayScope : ∀ f ∈ Δ, f.relabel scope ∈ Ω₁ :=
    extend (extend (extend stay retain) preserve) hold
  have uHeld := renameInto carrierU scope Ω₁ stayScope
  rw [carrierOn,carrierRename] at uHeld
  have uFree := renameInto freeU scope Ω₁ stayScope
  rw [atomRename'] at uFree
  have done := finish ζ total Ω₁ (u.relabel scope) w (extend keep stayScope) uHeld uFree
    (by simpa only [x₃,u₃,m₃,scope,total,Term.relabel_relabel,Function.comp_assoc] using target)
  simpa only [total,scope,n₃,n,formulaRelabelComposition,Function.comp_assoc] using done

#print axioms exact_SearchedVariableTargetFromRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyProofV2
