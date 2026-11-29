module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBody packedBodyRename)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (singletonSyntax)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof
  (exact_OpenSingletonRetainFree exact_OpenSingletonRetainBottom)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBoundDispatch singletonBound boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenBoundProgram)
open NumberedWindowInternalLiteralSingletonBoundOpenLambdaProof (exact_OpenSingletonBoundOtherTag)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsProofV1 (exact_OpenLexicalRawBoundExists)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1

attribute [local irreducible] programGraph

private theorem freeCase (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ty name : OTerm α) (goal : Formula α)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (freeTerm ty name)))
    (use : OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth (freeTerm ty name) goal) :
    D B Γ goal := by
  let W := branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch H U)
  have emitted : D B Γ (programGraph (singletonBound V H U) (suc (freeTerm ty name))
      ![arg,depth,freeTerm ty name]) :=
    exact_OpenSingletonRetainFree V W arg depth ty name inserted selected
  have keep : ∀ f ∈ Γ, f.relabel id ∈ Γ := by
    intro f mem
    simpa only [renameIdentity] using mem
  simpa only [renameIdentity] using use α id Γ (freeTerm ty name) keep
    (by simpa only [Term.relabel_id] using emitted)

private theorem bottomCase (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ty : OTerm α) (goal : Formula α)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (bottomTerm ty)))
    (use : OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth (bottomTerm ty) goal) :
    D B Γ goal := by
  let W := branch (singletonSyntax V) (constantZero 3) (singletonBoundDispatch H U)
  have emitted : D B Γ (programGraph (singletonBound V H U) (suc (bottomTerm ty))
      ![arg,depth,bottomTerm ty]) :=
    exact_OpenSingletonRetainBottom V W arg depth ty inserted selected
  have keep : ∀ f ∈ Γ, f.relabel id ∈ Γ := by
    intro f mem
    simpa only [renameIdentity] using mem
  simpa only [renameIdentity] using use α id Γ (bottomTerm ty) keep
    (by simpa only [Term.relabel_id] using emitted)

private theorem boundCase (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ty index : OTerm α) (goal : Formula α)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (namedTerm 1 ty index)))
    (emit : OpenLexicalPositiveRun (boundInstance H) B Γ arg depth (namedTerm 1 ty index) goal → D B Γ goal)
    (use : OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth (namedTerm 1 ty index) goal) :
    D B Γ goal := by
  apply emit
  intro β j Δ image keep actual
  have allowed := renameInto inserted j Δ keep
  have raw := renameInto selected j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at allowed
  simp only [unaryRename,sucRelabel,zRelabel,NumberedWindowInternalCoverNamedLeavesOpenDataProof.namedRename] at raw
  simp only [NumberedWindowInternalCoverNamedLeavesOpenDataProof.namedRename] at actual
  apply use β j Δ image keep
  simp only [NumberedWindowInternalCoverNamedLeavesOpenDataProof.namedRename]
  exact exact_OpenBoundProgram V H U (arg.relabel j) (depth.relabel j)
    (ty.relabel j) (index.relabel j) (suc image) allowed raw actual

private theorem packedRename {α β : Type} (tag : Nat) (fields : List (OTerm α)) (j : α → β) :
    (rawCons (numeral tag) (packedBody fields)).relabel j =
      rawCons (numeral tag) (packedBody (fields.map (fun t => t.relabel j))) := by
  rw [rawConsRename, numeralRename, packedBodyRename]

private theorem nonAtomicAt (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : Nat) (fields : List (OTerm α)) (arg depth image : OTerm α)
    (free : tag ≠ 0) (bound : tag ≠ 1) (bottom : tag ≠ 3)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (rawCons (numeral tag) (packedBody fields))))
    (actual : D B Γ (programGraph U (suc image) ![arg,depth,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (singletonBound V H U) (suc image)
      ![arg,depth,rawCons (numeral tag) (packedBody fields)]) :=
  exact_OpenSingletonBoundOtherTag V H U tag fields arg depth (suc image)
    free bound bottom inserted selected actual

attribute [local irreducible] singletonBound singletonBoundDispatch boundInstance rawCons packedBody

private theorem otherCase (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : Nat) (fields : List (OTerm α)) (arg depth : OTerm α) (goal : Formula α)
    (free : tag ≠ 0) (bound : tag ≠ 1) (bottom : tag ≠ 3)
    (inserted : D B Γ (unary V (suc z) arg))
    (selected : D B Γ (unary V (suc z) (rawCons (numeral tag) (packedBody fields))))
    (fallback : OpenLexicalPositiveRun U B Γ arg depth
      (rawCons (numeral tag) (packedBody fields)) goal → D B Γ goal)
    (use : OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth
      (rawCons (numeral tag) (packedBody fields)) goal) : D B Γ goal := by
  apply fallback
  intro β j Δ image keep actual
  have validArg := renameInto inserted j Δ keep
  have validRaw := renameInto selected j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at validArg validRaw
  have renamed := packedRename tag fields j
  rw [renamed] at validRaw actual
  have emitted := nonAtomicAt V H U B β Δ tag (fields.map (fun t => t.relabel j))
    (arg.relabel j) (depth.relabel j) image free bound bottom validArg validRaw actual
  apply use β j Δ image keep
  rw [renamed]
  exact emitted

private theorem packedDispatch {α : Type} (tag arity : Nat) (fields : List (OTerm α))
    (listed : (tag,arity) ∈ layout) (length : fields.length = arity)
    (P : OTerm α → Prop)
    (freeCase : ∀ ty name, P (freeTerm ty name))
    (boundCase : ∀ ty index, P (namedTerm 1 ty index))
    (bottomCase : ∀ ty, P (bottomTerm ty))
    (otherCase : tag ≠ 0 → tag ≠ 1 → tag ≠ 3 → P (rawCons (numeral tag) (packedBody fields))) :
    P (rawCons (numeral tag) (packedBody fields)) := by
  by_cases free : tag = 0
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at length
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at length
    simpa only [freeTerm,numeral,z] using freeCase ty name
  by_cases bound : tag = 1
  · subst tag
    have ar : arity = 2 := by simpa [layout] using listed
    rw [ar] at length
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at length
    simpa only [namedTerm, packedBody] using boundCase ty index
  by_cases bottom : tag = 3
  · subst tag
    have ar : arity = 1 := by simpa [layout] using listed
    rw [ar] at length
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at length
    simpa only [bottomTerm] using bottomCase ty
  exact otherCase free bound bottom

private theorem dispatch (V : Program 1) (H : Program 2) (U : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag arity : Nat) (fields : List (OTerm α)) (arg depth : OTerm α) (goal : Formula α)
    (listed : (tag,arity) ∈ layout) (length : fields.length = arity) :
    let raw := rawCons (numeral tag) (packedBody fields)
    D B Γ (unary V (suc z) arg) → D B Γ (unary V (suc z) raw) →
    (∀ ty index, OpenLexicalPositiveRun (boundInstance H) B Γ arg depth (namedTerm 1 ty index) goal →
      D B Γ goal) →
    (tag ≠ 0 → tag ≠ 1 → tag ≠ 3 → OpenLexicalPositiveRun U B Γ arg depth raw goal → D B Γ goal) →
    OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth raw goal → D B Γ goal := by
  intro raw inserted
  apply packedDispatch tag arity fields listed length (fun raw =>
    D B Γ (unary V (suc z) raw) →
    (∀ ty index, OpenLexicalPositiveRun (boundInstance H) B Γ arg depth (namedTerm 1 ty index) goal →
      D B Γ goal) →
    (tag ≠ 0 → tag ≠ 1 → tag ≠ 3 → OpenLexicalPositiveRun U B Γ arg depth raw goal → D B Γ goal) →
    OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth raw goal → D B Γ goal)
  · intro ty name selected _ _ use
    exact freeCase V H U B α Γ arg depth ty name goal inserted selected use
  · intro ty index selected emit _ use
    exact boundCase V H U B α Γ arg depth ty index goal inserted selected (emit ty index) use
  · intro ty selected _ _ use
    exact bottomCase V H U B α Γ arg depth ty goal inserted selected use
  · intro free bound bottom selected _ fallback use
    exact otherCase V H U B α Γ tag fields arg depth goal free bound bottom inserted selected
      (fallback free bound bottom) use

theorem exact_OpenLexicalBoundDispatch : OpenLexicalBoundDispatch := by
  intro F Decl TV HV U B α Γ tag arity fields arg depth goal V H raw
    listed length inserted selected fallback use
  have emit (ty index : OTerm α) :
      OpenLexicalPositiveRun (boundInstance H) B Γ arg depth (namedTerm 1 ty index) goal → D B Γ goal := by
    intro useBound
    apply exact_OpenLexicalRawBoundExists F Decl TV HV B α Γ arg depth ty index goal inserted
    intro β j Δ image keep actual
    apply useBound β j Δ image keep
    simpa only [NumberedWindowInternalCoverNamedLeavesOpenDataProof.namedRename] using actual
  exact dispatch V H U B α Γ tag arity fields arg depth goal listed length inserted selected emit fallback use

#print axioms exact_OpenLexicalBoundDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchProofV1
