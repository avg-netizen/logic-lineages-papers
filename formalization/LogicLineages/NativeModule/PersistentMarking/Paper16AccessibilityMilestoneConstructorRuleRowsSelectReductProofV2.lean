module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTyCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenGateProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCompositionCases)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue valueUnique outputTransport)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn emb zRelabel sucRelabel eqnRelabel zSubst sucSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.SourcePresentation (sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy decodeTy)
open NumberedWindowArithmeticTyCodeProof (roundtrip)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalProbeTargets (typeCode typedAt)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseApplicationFrontendOpenGateProof (readGuard)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
  (argumentOfSubst argumentsRename layerSubstOf relabelOfSubst)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn smaller lexBelow)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (binaryVecSubst)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress canonicalLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1 (exact_LabelReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainProofV1 (exact_SelectChainComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeProofV3 (exact_OpenSelectDispatch)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andI andL andR mp conjunctionElim typedSubst computableRename computableSubst)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Spine (ArrowPrefix)
open FinitePrefixProof (forward)
open TypeSupport (subtypes)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveGraph {β : Type} {Δ : List (Formula β)} {n : Nat}
    (j : α → β) (retain : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (p : Program n) (out : OTerm α) (xs : Fin n → OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph p out xs))) :
    Nonempty (Derivation B Δ (programGraph p (out.relabel j) (fun k => (xs k).relabel j))) := by
  simpa only [programRename] using renameInto h j Δ retain

private theorem moveYes {β : Type} {Δ : List (Formula β)} {n : Nat}
    (j : α → β) (retain : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (p : Program n) (xs : Fin n → OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph p (suc z) xs))) :
    Nonempty (Derivation B Δ (programGraph p (suc z) (fun k => (xs k).relabel j))) := by
  simpa only [sucRelabel,zRelabel] using moveGraph j retain p (suc z) xs h

private theorem sourceArgument (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (listed : τ ∈ types) (x a : OTerm α)
    (held : Nonempty (Derivation B Γ (argumentsComputable p h P types x)))
    (member : Nonempty (Derivation B Γ (argumentOf P x a)))
    (typed : Nonempty (Derivation B Γ (typedAt h τ a))) :
    Nonempty (Derivation B Γ (formula p τ a)) := by
  have row : Nonempty (Derivation B Γ (argumentsAt p h P τ x)) :=
    conjunctionElim _ held _ (List.mem_map.mpr ⟨τ,listed,rfl⟩)
  have actual := elimination B α 1 Γ (argumentsMatrix p h P τ x) (fun k => emb (![a] k)) row
  have substitute : (Sum.elim FirstOrder.Language.Term.var (fun k => emb (![a] k)) :
      α ⊕ Fin 1 → ID1Completion.InternalCalculus.Term α) =
      (fun k => emb (Sum.elim FirstOrder.Language.Term.var ![a] k)) := by
    funext k
    cases k <;> rfl
  rw [substitute] at actual
  simp only [argumentsMatrix,impSubst,conjunctionSubst,argumentOfSubst,typedSubst,
    computableSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr] at actual
  exact mp actual (andI member typed)

private theorem routeListed (K domains : List Ty) (result : Ty)
    (listed : (domains,result) ∈ selectRoutes K) : ArrowPrefix domains result ∈ K := by
  obtain ⟨accepted,member,route⟩ := List.mem_flatMap.mp listed
  obtain same | proper := List.mem_cons.mp route
  · cases same
    exact member
  · simpa only [(forward accepted domains result proper).2] using member

private theorem selfSubtype (τ : Ty) : τ ∈ subtypes τ := by
  cases τ <;> exact List.mem_cons_self

private theorem domainSubtype (domains : List Ty) (τ σ : Ty)
    (found : σ ∈ domains) : σ ∈ subtypes (ArrowPrefix domains τ) := by
  induction domains with
  | nil => cases found
  | cons first rest ih =>
    obtain same | tail := List.mem_cons.mp found
    · subst σ
      apply List.mem_cons_of_mem
      exact List.mem_append_left _ (selfSubtype first)
    · apply List.mem_cons_of_mem
      exact List.mem_append_right _ (ih tail)

private theorem selectArrowType (L : Program 3) (domains : List Ty) (τ : Ty) :
    selectArrow τ (selectArguments L domains) = ArrowPrefix domains τ := by
  induction domains with
  | nil => rfl
  | cons first rest ih =>
    change Ty.arrow first (selectArrow τ (selectArguments L rest)) = Ty.arrow first (ArrowPrefix rest τ)
    rw [ih]

private theorem typedSelection (H : Program 2) (σ : Ty) (p : Program 5)
    (xs : Fin 5 → OTerm α) (q : OTerm α)
    (held : Nonempty (Derivation B Γ (programGraph (selectTyped H σ p) (suc z) xs)))
    (got : Nonempty (Derivation B Γ (programGraph p q xs))) :
    Nonempty (Derivation B Γ (typedAt H (formulaType σ) q)) := by
  apply compositionRecover H ![literal 5 (typeCode (formulaType σ)),p] (suc z) xs
    ![numeral (typeCode (formulaType σ)),q] held
  intro k
  exact Fin.cases (literalGraph _ xs) (Fin.cases got (fun j => Fin.elim0 j)) k

private theorem copyReports (i : Program 1) (G : Program 3) (types : List Nat)
    (Q : Paper16AccessibilityMilestoneConstructorInductionTargetsV2.ConstructorPrograms)
    (H : Program 2) (source : Program 5) (args : List (Ty × Program 5))
    (σ : Ty) (arg : Program 5) (xs : Fin 5 → OTerm α) (found : (σ,arg) ∈ args)
    (tests : Nonempty (Derivation B Γ (programGraph (selectCopyChecks i G types Q H source args) (suc z) xs))) :
    Nonempty (Derivation B Γ (programGraph (selectTyped H σ arg) (suc z) xs)) ∧
      Nonempty (Derivation B Γ (programGraph
        (.composition (canonicalLower i G types Q) ![arg,source]) (suc z) xs)) := by
  induction args with
  | nil => cases found
  | cons pair rest ih =>
    obtain ⟨ρ,a⟩ := pair
    let lower := Program.composition (canonicalLower i G types Q) ![a,source]
    let tail := selectCopyChecks i G types Q H source rest
    have checks := conjunctionRecover (selectTyped H ρ a) (conjunction lower tail) xs tests
    have lowerAndTail := conjunctionRecover lower tail xs (andR checks)
    obtain equal | next := List.mem_cons.mp found
    · cases equal
      exact ⟨andL checks,andL lowerAndTail⟩
    · exact ih next (andR lowerAndTail)

private theorem applicationArgumentScalar (i : Program 1) (L : Program 3) (fn arg : Program 5)
    (xs : Fin 5 → OTerm α) (a : OTerm α)
    (tested : Nonempty (Derivation B Γ (programGraph (checkSelectApply i L fn arg) (suc z) xs)))
    (actual : Nonempty (Derivation B Γ (programGraph arg a xs))) :
    Nonempty (Derivation B Γ (programGraph i (suc z) ![a])) := by
  apply programCompositionCases (applicationGuard i L) ![fn,arg,selectApply L fn arg] (suc z) xs
    (programGraph i (suc z) ![a]) tested
  intro β j tape Δ retain ok fields
  simp only [programRename,sucRelabel,zRelabel] at ok ⊢
  let ys := fun k => (xs k).relabel j
  have val : Nonempty (Derivation B Δ (programGraph arg (tape 1) ys)) := fields 1
  have eq := valueUnique arg (tape 1) (a.relabel j) ys val (moveGraph j retain arg a xs actual)
  have tapeEq : (![tape 0,tape 1,tape 2] : Fin 3 → OTerm β) = tape := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun z => Fin.elim0 z))) k
  have accepted : Nonempty (Derivation B Δ (programGraph (applicationGuard i L) (suc z)
      ![tape 0,tape 1,tape 2])) := by
    rw [tapeEq]
    exact ok
  have correct := (readGuard i L (tape 0) (tape 1) (tape 2) accepted).2.1
  apply inputsTransport i (suc z) ![tape 1] (fun k => (![a] k).relabel j) _ correct
  intro k
  obtain rfl := Fin.eq_zero k
  exact eq

private theorem runArgumentScalar (i : Program 1) (L : Program 3) (fn : Program 5)
    (args : List (Ty × Program 5)) (σ : Ty) (arg : Program 5)
    (xs : Fin 5 → OTerm α) (a : OTerm α) (found : (σ,arg) ∈ args)
    (tested : Nonempty (Derivation B Γ (programGraph (selectRun i L fn args) (suc z) xs)))
    (actual : Nonempty (Derivation B Γ (programGraph arg a xs))) :
    Nonempty (Derivation B Γ (programGraph i (suc z) ![a])) := by
  induction args generalizing fn with
  | nil => cases found
  | cons pair rest ih =>
    obtain ⟨ρ,code⟩ := pair
    have parts := conjunctionRecover (checkSelectApply i L fn code)
      (selectRun i L (selectApply L fn code) rest) xs tested
    obtain equal | next := List.mem_cons.mp found
    · cases equal
      exact applicationArgumentScalar i L fn arg xs a (andL parts) actual
    · exact ih (selectApply L fn code) next (andR parts)

private theorem resultValue (out target : Program 5)
    (xs : Fin 5 → OTerm α) (y : OTerm α)
    (tested : Nonempty (Derivation B Γ (programGraph (.composition equalityTest ![out,target]) (suc z) xs)))
    (actual : Nonempty (Derivation B Γ (programGraph target y xs))) :
    Nonempty (Derivation B Γ (programGraph out y xs)) := by
  apply programCompositionCases equalityTest ![out,target] (suc z) xs
    (programGraph out y xs) tested
  intro β j tape Δ retain ok fields
  rw [programRename]
  simp only [sucRelabel,zRelabel] at ok
  let ys := fun k => (xs k).relabel j
  have v : Nonempty (Derivation B Δ (programGraph out (tape 0) ys)) := fields 0
  have u : Nonempty (Derivation B Δ (programGraph target (tape 1) ys)) := fields 1
  have tapeEq : (![tape 0,tape 1] : Fin 2 → OTerm β) = tape := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (fun z => Fin.elim0 z)) k
  have accepted : Nonempty (Derivation B Δ (programGraph equalityTest (suc z) ![tape 0,tape 1])) := by
    rw [tapeEq]
    exact ok
  obtain ⟨e₁⟩ := equalityOfAcceptance (tape 0) (tape 1) accepted
  obtain ⟨e₂⟩ := valueUnique target (tape 1) (y.relabel j) ys u (moveGraph j retain target y xs actual)
  exact outputTransport out (tape 0) (y.relabel j) ys ⟨trans e₁ e₂⟩ v

private theorem lexSubst {β : Type} (Q : ConstructorPrograms) (y x : OTerm α)
    (ts : α → OTerm β) :
    (lexBelow Q y x).subst (fun a => emb (ts a)) = lexBelow Q (y.subst ts) (x.subst ts) := by
  simp only [lexBelow,programSubst,binaryVecSubst,sucSubst,zSubst]

private theorem smallerRename {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    {β : Type} (x : OTerm α) (j : α → β) :
    (smallerOn A c P Q x).relabel j = smallerOn A c P Q (x.relabel j) := by
  apply relabelOfSubst j
  unfold smallerOn smaller
  apply layerSubstOf
  simp only [lexSubst,liftSubst,← termRelabelAsSubst x j,Term.subst,Sum.elim_inr]

private theorem selectResultType (domains : List Ty) (result τ : Ty) (xs : Fin 5 → OTerm α)
    (typeKnown : Nonempty (Derivation B Γ (eqn (xs 1) (numeral (encodeTy τ)))))
    (check : Nonempty (Derivation B Γ
      (programGraph (selectRouteWitness domains result) (suc z) xs))) :
    result = τ ∨ Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  let p := Program.composition equalityTest ![.projection (1 : Fin 5),literal 5 (encodeTy result)]
  let q := Program.composition equalityTest ![selectPayloadField 2,
    literal 5 (NumberedWindowFieldAlgorithm.pack (domains.map encodeTy))]
  have held := andL (conjunctionRecover p q xs check)
  have yes : Nonempty (Derivation B Γ (programGraph equalityTest (suc z)
      ![xs 1,numeral (encodeTy result)])) := by
    apply compositionRecover equalityTest ![.projection 1,literal 5 (encodeTy result)]
      (suc z) xs ![xs 1,numeral (encodeTy result)] held
    intro k
    exact Fin.cases (projectionValue 1 xs) (Fin.cases (literalGraph _ xs) (fun j => Fin.elim0 j)) k
  obtain ⟨rType⟩ := equalityOfAcceptance (xs 1) (numeral (encodeTy result)) yes
  obtain ⟨tType⟩ := typeKnown
  by_cases eq : encodeTy result = encodeTy τ
  · left
    apply Option.some.inj
    simpa only [roundtrip] using congrArg decodeTy eq
  · exact Or.inr ⟨numeralNeApply _ _ eq (trans (symm rType) tType)⟩

theorem exact_SelectReductFromCanonicalGate : SelectReductFromCanonicalGate := by
  intro S K W A c P Q slot bf ef τ closed resultIn headRule argumentRule comparisonRule α Γ xs x y
    typeKnown sourceValue targetValue sourceArgs smaller accepted
  let B := sourceBody A.presentation c
  let H := chosenH A.probes W
  let base := endpointAddress A.least 2
  let target := endpointAddress A.least 4
  let types := K.map encodeTy
  apply exact_OpenSelectDispatch A.scalar A.least slot types Q H (selectRoutes K) B α Γ xs
    (computableOn A τ y) accepted
  intro domains result route Δ keep held
  let fn := selectAddress slot (ArrowPrefix domains result) selectedSeed
  let args := selectArguments slot domains
  let isFn := selectTyped H (ArrowPrefix domains result) fn
  let sourceMember := Program.composition (constructorArgument A.scalar slot types) ![base,fn]
  let copies := selectCopyChecks A.scalar slot types Q H base args
  let run := selectRun A.scalar A.least fn args
  let out := selectResult A.least fn args
  let eq := Program.composition equalityTest ![out,target]
  have h₁ := conjunctionRecover (selectRouteWitness domains result)
    (conjunction isFn (conjunction sourceMember (conjunction copies (conjunction run eq)))) xs held
  have h₂ := conjunctionRecover isFn (conjunction sourceMember (conjunction copies (conjunction run eq))) xs (andR h₁)
  have h₃ := conjunctionRecover sourceMember (conjunction copies (conjunction run eq)) xs (andR h₂)
  have h₄ := conjunctionRecover copies (conjunction run eq) xs (andR h₃)
  have h₅ := conjunctionRecover run eq xs (andR h₄)
  have resultTag := selectResultType domains result τ xs
    (typeKnown.map (Derivation.weakening keep)) (andL h₁)
  obtain resultKnown | impossible := resultTag
  · have fnListed := routeListed K domains result route
    have selectedResult := resultValue out target xs y (andR h₅)
      (targetValue.map (Derivation.weakening keep))
    have sourceValue' := sourceValue.map (Derivation.weakening keep)
    have sourceArgs' := sourceArgs.map (Derivation.weakening keep)
    have smaller' := smaller.map (Derivation.weakening keep)
    have computed : D A.presentation c Δ (computableOn A result y) := by
      apply exact_SelectChainComputable A.scalar A.least fn args result B α Δ xs y (andL h₅) selectedResult
      · intro β j Ω a retain actual
        rw [selectArrowType slot domains result]
        let ys := fun k => (xs k).relabel j
        have typed := typedSelection H (ArrowPrefix domains result) fn ys a
          (moveYes j retain isFn xs (andL h₂)) actual
        have before := moveGraph j retain base x xs sourceValue'
        have member : D A.presentation c Ω (argumentOf P (x.relabel j) a) := by
          rw [argumentOf,argumentRule]
          apply compositionRecover (constructorArgument A.scalar slot types) ![base,fn]
            (suc z) ys ![x.relabel j,a] (moveYes j retain sourceMember xs (andL h₃))
          intro k
          exact Fin.cases before (Fin.cases actual (fun n => Fin.elim0 n)) k
        have heldArgs := renameInto sourceArgs' j Ω retain
        rw [argumentsRename] at heldArgs
        exact sourceArgument (windowApp A) H P (K.map formulaType) (formulaType (ArrowPrefix domains result))
          (List.mem_map.mpr ⟨ArrowPrefix domains result,fnListed,rfl⟩) (x.relabel j) a heldArgs member typed
      · intro σ prog found β j Ω a retain actual
        let ys := fun k => (xs k).relabel j
        obtain ⟨ρ,domainIn,choice⟩ := List.mem_map.mp found
        have listed : σ ∈ K := by
          have eqType : ρ = σ := congrArg Prod.fst choice
          subst ρ
          exact closed (ArrowPrefix domains result) fnListed σ (domainSubtype domains result σ domainIn)
        obtain ⟨typedGiven,earlierGiven⟩ := copyReports A.scalar slot types Q H base args
          σ prog ys found (moveYes j retain copies xs (andL h₄))
        have typed := typedSelection H σ prog ys a typedGiven actual
        have scalar := runArgumentScalar A.scalar A.least fn args σ prog ys a found
          (moveYes j retain run xs (andL h₅)) actual
        have carrier : D A.presentation c Ω (carrierOn A c a) :=
          (exact_DomainRules A.scalar (jRaw A.scalar) A.path
            (dCore A.scalar A.path permutation) false c B β Ω a).mpr scalar
        have before := moveGraph j retain base x xs sourceValue'
        have lower : D A.presentation c Ω (Accepted (canonicalLower A.scalar slot types Q) a (x.relabel j)) := by
          apply compositionRecover (canonicalLower A.scalar slot types Q) ![prog,base]
            (suc z) ys ![a,x.relabel j] earlierGiven
          intro k
          exact Fin.cases actual (Fin.cases before (fun n => Fin.elim0 n)) k
        have argsReport := renameInto sourceArgs' j Ω retain
        rw [argumentsRename] at argsReport
        have earlier := renameInto smaller' j Ω retain
        rw [smallerRename] at earlier
        exact exact_LabelReductFromCanonicalGate S K W A c P Q slot bf ef σ listed
          headRule argumentRule comparisonRule β Ω a (x.relabel j) carrier typed argsReport earlier (Or.inr lower)
    simpa only [resultKnown] using computed
  · exact impossible.map Derivation.explosion

#print axioms exact_SelectReductFromCanonicalGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectReductProofV2
