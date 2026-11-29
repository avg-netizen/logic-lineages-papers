module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.ConditionalJUnionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedScratchMemberProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Exact base and extra accessibility using one shared slot least program.
The same argument works on the immutable installed presentation when
the new least query checks the correct raw type first. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (membership)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (elimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb suc z)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.SourceComputabilityCompletion.InverseApplicationSyntaxProof (membershipRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ConditionalJUnionProof (allIntro)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDirectTypedScratchMemberTargets (fromMember)
open NumberedWindowInternalDirectTypedScratchMemberProof (exact_TypedScratchMember)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralJCompleteProof (exact_LiteralParsedJ)
open NumberedWindowInternalLiteralSparseJFoldSyntaxProof (scalarMembers)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (ConstructorBagAccessRowsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagOutput exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (argumentOfSubst argumentsRename)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (baseOf extrasOf)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (conjunctionElim typedSubst computableSubst mp andI impI hyp wk)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowApp)

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem argumentAt {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (τMem : τ ∈ types) (x a : OTerm α)
    (args : Nonempty (Derivation body Γ (argumentsComputable p h P types x)))
    (member : Nonempty (Derivation body Γ (argumentOf P x a)))
    (typed : Nonempty (Derivation body Γ (typedAt h τ a))) :
    Nonempty (Derivation body Γ (formula p τ a)) := by
  have row : Nonempty (Derivation body Γ (argumentsAt p h P τ x)) :=
    conjunctionElim _ args _ (List.mem_map.mpr ⟨τ, τMem, rfl⟩)
  have at' := elimination body α 1 Γ (argumentsMatrix p h P τ x)
    (fun i => emb (![a] i)) row
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![a] i)) :
      α ⊕ Fin 1 → ID1Completion.InternalCalculus.Term α) =
      (fun k => emb (Sum.elim FirstOrder.Language.Term.var ![a] k)) := by
    funext k
    cases k <;> rfl
  rw [he] at at'
  simp only [argumentsMatrix, impSubst, conjunctionSubst, argumentOfSubst, typedSubst,
    computableSubst, witnessLift, FirstOrder.Language.Term.subst, Sum.elim_inr] at at'
  exact mp at' (andI member typed)

private theorem bagAccess (A : InstalledWindow S K W) (L₀ slotLeast : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms)
    (guard : A.probes.applicationGuard = windowApp A)
    (joined : JoinedAt A L₀ U c) (typing : CarrierTypingCases A c)
    (argCode : P.argument = constructorArgument A.scalar slotLeast (K.map encodeTy))
    {α : Type} {Γ : List (Formula α)} (x m : OTerm α) (extras : Bool)
    (args : D A.presentation c Γ (argumentsOn A P x))
    (bag : D A.presentation c Γ
      (unary (coordinateBag A.scalar slotLeast (K.map encodeTy) extras) m x)) :
    D A.presentation c Γ (membership true m) := by
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  let check := scratchBag A.scalar slotLeast types extras
  apply exact_BagOutput A.scalar slotLeast types extras B α Γ x m (membership true m) bag
  intro β j Δ scratch keep read parsed typed
  let y := x.relabel j
  let out := m.relabel j
  have args' := renameInto args j Δ keep
  rw [argumentsRename] at args'
  have all : D A.presentation c Δ (scalarMembers scratch) := by
    let k : β → β ⊕ Fin 1 := Sum.inl
    let a : OTerm (β ⊕ Fin 1) := .var (.inr 0)
    let M := memberGraph (scratch.relabel k) a
    let Ω := M :: Δ.map (fun f => f.relabel k)
    have stay (f : Formula β) (hf : f ∈ Δ) : f.relabel k ∈ Ω :=
      List.mem_cons_of_mem M (List.mem_map.mpr ⟨f, hf, rfl⟩)
    have mem : D A.presentation c Ω M := hyp
    have read' := moveReport k Ω stay check scratch y read
    have arg : D A.presentation c Ω (argumentOf P (y.relabel k) a) := by
      simpa only [argumentOf, argCode] using
        exact_BagMemberArgument A.scalar slotLeast types extras B _ Ω
          (y.relabel k) (scratch.relabel k) a read' mem
    have typed' := moveReport k Ω stay (typedScratch A.scalar) (suc z) scratch typed
    have typed'' : D A.presentation c Ω (unary (typedScratch A.scalar) (suc z) (scratch.relabel k)) := by
      simpa only [ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,
        ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel] using typed'
    have allScalar := exact_TypedScratchMember A.scalar B _ Ω (scratch.relabel k) a
    have raw : D A.presentation c Ω (unary A.scalar (suc z) a) := by
      apply mp (f := unary (typedScratch A.scalar) (suc z) (scratch.relabel k) ⊓ M)
      · exact allScalar
      · exact andI typed'' mem
    have carr : D A.presentation c Ω (carrierOn A c a) :=
      (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
        false c B _ Ω a).2 raw
    have args'' := renameInto args' k Ω stay
    rw [argumentsRename] at args''
    apply allIntro
    apply impI
    change D A.presentation c Ω (membership false a)
    apply typing _ Ω a (membership false a) carr
    intro τ τMem
    have tag : D A.presentation c (typedOn A τ a :: Ω) (typedOn A τ a) := hyp
    have C : D A.presentation c (typedOn A τ a :: Ω) (computableOn A τ a) :=
      argumentAt (windowApp A) (chosenH A.probes W) P (K.map formulaType)
        (formulaType τ) (List.mem_map.mpr ⟨τ, τMem, rfl⟩) (y.relabel k) a (wk args'') (wk arg) tag
    exact joined.typedComputableToMember (formulaType τ) _ _ a tag
      (by simpa only [guard] using C)
  rw [membershipRename]
  change D A.presentation c Δ (membership true out)
  exact exact_LiteralParsedJ A.scalar A.path c β Δ out scratch parsed typed all

theorem exact_ConstructorBagAccessRowsAt : ConstructorBagAccessRowsAt := by
  intro S K W A L₀ slotLeast U c P Q guard joined typing argCode baseCode extrasCode
  constructor
  · intro α Γ x m _ _ args bag
    exact bagAccess A L₀ slotLeast U c P guard joined typing argCode x m false args
      (by simpa only [baseOf, baseCode, unary] using bag)
  · intro α Γ x m _ _ args bag
    exact bagAccess A L₀ slotLeast U c P guard joined typing argCode x m true args
      (by simpa only [extrasOf, extrasCode, unary] using bag)

#print axioms exact_ConstructorBagAccessRowsAt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1
