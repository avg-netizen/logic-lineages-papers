module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontOpenProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicTerminalRunProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootCallPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFallbackUnderlyingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFallbackDecoderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFirstTickSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawGuardOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDualTypedRawProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Proofs of the frozen `OpenLowRootBottom`, `OpenBoundRawStep`, `OpenLambdaRawStepClass`
(`Paper16AccessibilityMilestoneHeadRawStepTargetsV2`; Fable D2, 28 November 2026).

Bound source: neither context callback can produce a frame (the function frame needs an auxiliary
source, the contextual checker is `headOther`, the lambda frame needs a lambda source), so the
accepted own run is a root call (`exact_OpenLiteralTerminalOwnRunRoot`); the root call is opened
leaf by leaf. Lambda source: the coordinator's `exact_OpenLambdaTypedRawCases` with the same root
analysis. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue valueUnique headTransport)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm cancelSuc sucNeZeroApply)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw chosenFrame termShape)
open NumberedWindowInternalSparseRawTick (rootCall rootTest tagFiveTest)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit exact_OpenLiteralRootCaseElimination)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root shapes)
open NumberedWindowInternalLiteralRootCallPayloadProof (exact_OpenLiteralRootCallPayload)
open NumberedWindowInternalLiteralAuxFallback (auxiliaryFallback sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf
open NumberedWindowInternalLiteralAuxRootLeafFieldsProof (sourceParts)
open NumberedWindowInternalLiteralAuxFirstTickSupportProof (shapeReject)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof
  (atomicRoot atomicFallback rootBottomComparison)
open NumberedWindowInternalLiteralAtomicFallbackDecoderProof (exact_OpenAtomicFallbackUnderlying)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (exact_OpenLiteralAtomicNoFunctionFrame)
open NumberedWindowInternalLiteralAtomicTerminalRunProof (exact_OpenLiteralTerminalOwnRunRoot)
open NumberedWindowInternalLiteralDualTypedRawProof (dualTypedRaw exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (joinedAuxiliaryWindow selectedBiAuxCoveredWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf literalBetaLeaf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm exact_OpenLiteralBetaCalls)
open NumberedWindowInternalLiteralLambdaFrameProof
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (LambdaParts)
open NumberedWindowInternalLiteralLambdaFallbackOpenProof
  (exact_OpenLambdaFallbackCall exact_OpenClippedLambdaFallbackCall)
open NumberedWindowInternalLiteralLambdaFallbackUnderlyingProof
  (exact_OpenLambdaRejectsAuxiliarySource)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaTypedRawCasesProof (exact_OpenLambdaTypedRawCases)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2
open Paper16AccessibilityMilestoneSourceFrontOpenProofV2
open Paper16AccessibilityMilestoneHeadRawStepTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem disjRename {β : Type} (P Q : Formula α) (j : α → β) :
    (P ⊔ Q).relabel j = P.relabel j ⊔ Q.relabel j := rfl

private def orLeft {p q : Formula α} (d : Derivation B Γ p) : Derivation B Γ (p ⊔ q) :=
  Derivation.implicationIntroduction (Derivation.explosion
    (Derivation.implicationElimination (Derivation.hypothesis List.mem_cons_self) (addHyp d p.not)))

private def orRight {p q : Formula α} (d : Derivation B Γ q) : Derivation B Γ (p ⊔ q) :=
  Derivation.implicationIntroduction (addHyp d p.not)

/-- A source whose head cell is 1 is not an auxiliary application. -/
theorem headOneNotAux (q w r : OTerm α) (held : D B Γ (unary cellHead (numeral 1) q)) :
    D B Γ (programGraph sourceIsAux z ![q,w,r]) := by
  let E := bit sourceIsAux (![q,w,r] : Fin 3 → OTerm α)
  have no : D B (E :: Γ) (⊥ : Formula α) := by
    apply sourceParts q w r ⊥ ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ d c f a keep same _
    have head := renameInto held j Δ (fun φ h => keep φ (List.mem_cons_of_mem _ h))
    rw [unaryRename,numeralRename] at head
    obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral 6 : OTerm β) (packedBody [d,c,f,a])
    have aux : D B Δ (unary cellHead (numeral 6) (auxiliaryTerm d c f a)) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
    obtain ⟨eq⟩ := same
    have six := headTransport cellHead (numeral 6) (auxiliaryTerm d c f a) (q.relabel j) ![]
      ⟨symm eq⟩ aux
    obtain ⟨absurd⟩ := valueUnique cellHead (numeral 1) (numeral 6) ![q.relabel j] head six
    exact ⟨sucNeZeroApply (symm (cancelSuc absurd))⟩
  obtain ⟨no⟩ := no
  exact shapeReject (literal 1 6) 4 0 ![q,w,r] ⟨Derivation.implicationIntroduction no⟩

/-- The atom guard of the root dispatcher can be removed from an accepted call. -/
theorem atomicRootUnderlying (p : Program 3) (xs : Fin 3 → OTerm α)
    (held : D B Γ (bit (atomicRoot p) xs)) : D B Γ (bit p xs) := by
  let F := onRaw freeTest 0
  let T := onRaw bottomTest 0
  let bad := constantZero 3
  let side := branch T p bad
  let main := conjunction p rootBottomComparison
  apply optionGraphCases F xs (bit p xs)
  · intro β j Δ keep notFree
    simp only [bit,programRename,sucRelabel,zRelabel]
    let ys : Fin 3 → OTerm β := fun k => (xs k).relabel j
    have same := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at same
    have inner := zeroBranchElim F side main (suc z) ys notFree same
    apply optionGraphCases T ys (programGraph p (suc z) ys)
    · intro γ l Ω stay notBottom
      rw [programRename,sucRelabel,zRelabel]
      have selected := renameInto inner l Ω stay
      simp only [programRename,sucRelabel,zRelabel] at selected
      exact zeroBranchElim T p bad (suc z) _ notBottom selected
    · intro γ l Ω pred stay bottom
      have selected := renameInto inner l Ω stay
      simp only [programRename,sucRelabel,zRelabel] at selected
      exact (zeroAccepted _ z
        (successorBranchElim T p bad (suc z) pred _ bottom selected)).map Derivation.explosion
  · intro β j Δ pred keep free
    simp only [bit,programRename,sucRelabel,zRelabel]
    let ys : Fin 3 → OTerm β := fun k => (xs k).relabel j
    have same := renameInto held j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at same
    have selected := successorBranchElim F side main (suc z) pred ys free same
    obtain ⟨row⟩ := conjunctionRecover p rootBottomComparison ys selected
    exact ⟨Derivation.conjunctionLeft row⟩

theorem exact_OpenLowRootBottom : OpenLowRootBottom := by
  intro Vb U leaves B α Γ q w r P low held
  apply exact_OpenLiteralRootCallPayload P ![q,w,r]
    (unary (nodeGood (literal 1 3) 1) (suc z) r) held
  intro β j Δ payload keep _ accepted
  rw [unaryRename,sucRelabel,zRelabel]
  let ys : Fin 3 → OTerm β := ![q.relabel j,payload,r.relabel j]
  have inner : D B Δ (bit (root (leafAtAuxiliary (withBetaLeaf Vb U (headFrontLeaf leaves)))) ys) :=
    atomicRootUnderlying _ ys accepted
  have low' : D B Δ (unary cellHead (numeral 1) (q.relabel j)) ∨
      D B Δ (unary cellHead (numeral 2) (q.relabel j)) := by
    rcases low with h | h
    · left
      have m := renameInto h j Δ keep
      rw [unaryRename,numeralRename] at m
      exact m
    · right
      have m := renameInto h j Δ keep
      rw [unaryRename,numeralRename] at m
      exact m
  have noAux : D B Δ (programGraph sourceIsAux z ys) := by
    rcases low' with h | h
    · exact headOneNotAux (q.relabel j) payload (r.relabel j) h
    · exact exact_OpenLambdaRejectsAuxiliarySource (q.relabel j) payload (r.relabel j) h
  have tests : D B Δ (bit (headTest 1) ys) ∨ D B Δ (bit (headTest 2) ys) := by
    rcases low' with h | h
    · exact Or.inl (exact_OpenHeadTest 1 B β Δ (q.relabel j) payload (r.relabel j) h)
    · exact Or.inr (exact_OpenHeadTest 2 B β Δ (q.relabel j) payload (r.relabel j) h)
  apply exact_OpenLiteralRootCaseElimination
    (leafAtAuxiliary (withBetaLeaf Vb U (headFrontLeaf leaves))) ys _ inner
  intro tag arity known Θ extend _ selected
  have narrow : tag < 6 ∨ tag = 6 ∨ tag = 7 := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at known
    rcases known with h | h | h | h | h | h | h | h <;> omega
  have noAux' : D B Θ (programGraph sourceIsAux z ys) := noAux.map (Derivation.weakening extend)
  rcases narrow with small | six | seven
  · have opened := selected
    simp only [leafAtAuxiliary,if_pos small] at opened
    have core := zeroBranchElim sourceIsAux (withBetaLeaf Vb U (headFrontLeaf leaves) tag)
      (constantZero 3) (suc z) ys noAux' opened
    have ne6 : tag ≠ 6 := by omega
    simp only [withBetaLeaf,if_neg ne6] at core
    have tests' : D B Θ (bit (headTest 1) ys) ∨ D B Θ (bit (headTest 2) ys) := by
      rcases tests with h | h
      · exact Or.inl (h.map (Derivation.weakening extend))
      · exact Or.inr (h.map (Derivation.weakening extend))
    exact (exact_OpenHeadFrontLeafReject leaves tag small B β Θ ys tests' core).map
      Derivation.explosion
  · subst six
    have core := zeroBranchElim sourceIsAux (withBetaLeaf Vb U (headFrontLeaf leaves) 6)
      (conjunction (withBetaLeaf Vb U (headFrontLeaf leaves) 6) functionLambdaHeader)
      (suc z) ys noAux' selected
    obtain ⟨both⟩ := conjunctionRecover _ (literalBetaLeaf Vb U) ys core
    have calls := exact_OpenLiteralBetaCalls Vb U (q.relabel j) payload (r.relabel j)
      ⟨Derivation.conjunctionRight both⟩
    obtain ⟨bad⟩ := valueUnique sourceIsAux (suc z) z ys calls.source noAux'
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · subst seven
    have core := zeroBranchElim sourceIsAux (withBetaLeaf Vb U (headFrontLeaf leaves) 7)
      (conjunction (withBetaLeaf Vb U (headFrontLeaf leaves) 7) targetBottom)
      (suc z) ys noAux' selected
    have shaped := (exact_OpenHeadFrontLeafBottom leaves B β Θ ys core).2
    apply compositionRecover (nodeGood (literal 1 3) 1) (fun _ : Fin 1 => .projection 2) (suc z)
      ys ![r.relabel j] shaped
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 2 ys

/-- At a source with head cell 1 the installed contextual callback cannot return a frame. -/
theorem boundFallbackAbsurd (other : Program 3) (q w r n : OTerm α)
    (head : D B Γ (unary cellHead (numeral 1) q))
    (held : D B Γ (programGraph (fullLambdaFallback (headOther other)) (suc n) ![q,w,r])) :
    D B Γ (⊥ : Formula α) := by
  let F := fallback (lambdaFallback (headOther other))
  let tape : Fin 3 → OTerm α := ![q,w,r]
  have no := headOneNotAux q w r head
  have arc := zeroBranchElim sourceIsAux (atomicFallback F)
    (branch tagFiveTest (constantZero 3) chosenFrame) (suc n) tape no held
  have under := exact_OpenAtomicFallbackUnderlying F q w r n arc
  obtain ⟨lam⟩ := exact_OpenClippedLambdaFallbackCall (headOther other) q w r n under
  obtain ⟨one⟩ := exact_OpenHeadTest 1 B α Γ q w r head
  let ok := bit lambdaWitnessTest tape
  have yesCase : D B (ok :: Γ) (⊥ : Formula α) := by
    have test : D B (ok :: Γ) ok := ⟨Derivation.hypothesis List.mem_cons_self⟩
    apply exact_OpenLambdaFallbackCall (headOther other) q w r n ⊥ test ⟨addHyp lam _⟩
    intro β j Δ d a child e b keep parts _
    have h := renameInto head j Δ (fun φ m => keep φ (List.mem_cons_of_mem _ m))
    rw [unaryRename,numeralRename] at h
    obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral 2 : OTerm β) (packedBody [d,a])
    have lamHead : D B Δ (unary cellHead (numeral 2) (rawLambdaTerm d a)) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
    obtain ⟨eq⟩ := parts.source
    have two := headTransport cellHead (numeral 2) (rawLambdaTerm d a) (q.relabel j) ![]
      ⟨symm eq⟩ lamHead
    obtain ⟨absurd⟩ := valueUnique cellHead (numeral 1) (numeral 2) ![q.relabel j] h two
    exact ⟨sucNeZeroApply (symm (cancelSuc absurd))⟩
  have noCase : D B (ok.not :: Γ) (⊥ : Formula α) := by
    have tagZero := shapeReject (literal 1 1) 1 1 tape
      (⟨Derivation.hypothesis List.mem_cons_self⟩ : D B (ok.not :: Γ) ok.not)
    have defaultRun := zeroBranchElim lambdaWitnessTest (otherLambdaCases (headOther other))
      chosenLambdaFrame (suc n) tape tagZero ⟨addHyp lam _⟩
    have first : D B (ok.not :: Γ) (bit (headTest 1) tape) := ⟨addHyp one _⟩
    apply optionGraphCases lambdaHeadTest tape (⊥ : Formula α)
    · intro β j Δ keep zero
      let ys : Fin 3 → OTerm β := fun k => (tape k).relabel j
      have run := renameInto defaultRun j Δ keep
      simp only [programRename,sucRelabel] at run
      have inner := zeroBranchElim lambdaHeadTest (headOther other) (constantZero 3)
        (suc (n.relabel j)) ys zero run
      have t1 := renameInto first j Δ keep
      simp only [bit,programRename,sucRelabel,zRelabel] at t1
      exact exact_OpenHeadOtherReject other B β Δ ys (n.relabel j) t1 inner
    · intro β j Δ pred keep yes
      let ys : Fin 3 → OTerm β := fun k => (tape k).relabel j
      have run := renameInto defaultRun j Δ keep
      simp only [programRename,sucRelabel] at run
      exact zeroAccepted ys (n.relabel j) (successorBranchElim lambdaHeadTest (headOther other)
        (constantZero 3) (suc (n.relabel j)) pred ys yes run)
  obtain ⟨y⟩ := yesCase
  obtain ⟨nn⟩ := noCase
  exact ⟨disjunctionElimination (excludedMiddle ok) (Derivation.implicationIntroduction y)
    (Derivation.implicationIntroduction nn)⟩

/-- Hence that callback has value zero at such a source. -/
theorem boundNoFallback (other : Program 3) (q w r : OTerm α)
    (head : D B Γ (unary cellHead (numeral 1) q)) :
    D B Γ (programGraph (fullLambdaFallback (headOther other)) z ![q,w,r]) := by
  apply optionGraphCases (fullLambdaFallback (headOther other)) ![q,w,r]
    (programGraph (fullLambdaFallback (headOther other)) z ![q,w,r])
  · intro β j Δ keep zero
    simp only [programRename,zRelabel]
    exact zero
  · intro β j Δ n keep yes
    rw [tripleInputsRename] at yes
    have h := renameInto head j Δ keep
    rw [unaryRename,numeralRename] at h
    exact (boundFallbackAbsurd other (q.relabel j) (w.relabel j) (r.relabel j) n h yes).map
      Derivation.explosion

theorem exact_OpenBoundRawStep : OpenBoundRawStep := by
  intro s base T V TV baseM Vb U leaves other B α Γ ctx ty q w r raw Q header steps
  let leaf := withBetaLeaf Vb U (headFrontLeaf leaves)
  let A := selectedBiAuxCoveredWindow s base T V TV baseM
  let Z := selectedBiAuxWindow s base T V TV baseM
  let Va := unitAuxSyntax V TV
  let P₀ := root (leafAtAuxiliary leaf)
  let P := atomicRoot P₀
  let F := fallback (lambdaFallback (headOther other))
  let Ff := fullLambdaFallback (headOther other)
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  have old := exact_OpenLiteralAtomicRawUnderlying (dualTypedRaw P₀ F A Z Va) xs steps
  obtain ⟨outer⟩ := exact_OpenDualTypedRawEndpoints P₀ F A Z Va ctx ty q w r old
  obtain ⟨codec⟩ := exact_OpenTypedRaw5 B P Ff A Va α Γ ctx ty q w r
  have fields := Derivation.implicationElimination (Derivation.conjunctionLeft codec)
    (Derivation.conjunctionLeft outer)
  let strict := Derivation.conjunctionRight outer
  let window := Derivation.conjunctionRight fields
  have a := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty q).mpr
    ⟨⟨Derivation.conjunctionLeft strict⟩,⟨Derivation.conjunctionLeft window⟩⟩
  have b := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty r).mpr
    ⟨⟨Derivation.conjunctionRight strict⟩,⟨Derivation.conjunctionRight window⟩⟩
  have success : D B Γ (programGraph (ownRun P Ff) (suc z) ![q,w,r]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft fields)⟩
  have notAux : D B Γ (unary termShape z q) := by
    apply compositionRecover termShape (fun _ : Fin 1 => .projection 0) z ![q,w,r] ![q]
      (headOneNotAux q w r header)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 (![q,w,r] : Fin 3 → OTerm α)
  have noFast := exact_OpenLiteralAtomicNoFunctionFrame q w r notAux
  have noFallback := boundNoFallback other q w r header
  have rooted := exact_OpenLiteralTerminalOwnRunRoot P Ff q w r noFast noFallback success
  exact ⟨exact_OpenLowRootBottom Vb U leaves B α Γ q w r (Or.inl header) rooted,a,b⟩

theorem exact_OpenLambdaRawStepClass : OpenLambdaRawStepClass := by
  intro s base T V TV baseM Vb U leaves other B α Γ ctx ty q w r raw Q header steps
  have windows : D B Γ (windowAt Q ctx ty q ⊓ windowAt Q ctx ty r) := by
    apply exact_OpenLambdaTypedRawCases s base T V TV baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (headOther other) ctx ty q w r _ header steps
    · intro a b β j Δ keep _ _
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      exact renameInto ⟨Derivation.conjunctionIntroduction a b⟩ j Δ keep
    · intro a b β j Δ d x inner e y keep _ _
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      exact renameInto ⟨Derivation.conjunctionIntroduction a b⟩ j Δ keep
  have split : D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) r ⊔
      unary cellHead (numeral 2) r) := by
    apply exact_OpenLambdaTypedRawCases s base T V TV baseM
      (withBetaLeaf Vb U (headFrontLeaf leaves)) (headOther other) ctx ty q w r _ header steps
    · intro _ _ β j Δ keep _ rootBit
      rw [disjRename,unaryRename,unaryRename,sucRelabel,zRelabel,numeralRename]
      have h := renameInto header j Δ keep
      rw [unaryRename,numeralRename] at h
      obtain ⟨bottom⟩ := exact_OpenLowRootBottom Vb U leaves B β Δ (q.relabel j) (w.relabel j)
        (r.relabel j) (Or.inr h) rootBit
      exact ⟨orLeft bottom⟩
    · intro _ _ β j Δ d x inner e y keep parts _
      rw [disjRename,unaryRename,unaryRename,sucRelabel,zRelabel,numeralRename]
      obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) (numeral 2 : OTerm β) (packedBody [e,y])
      have lamHead : D B Δ (unary cellHead (numeral 2) (rawLambdaTerm e y)) :=
        ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
      obtain ⟨eq⟩ := parts.target
      obtain ⟨two⟩ := headTransport cellHead (numeral 2) (rawLambdaTerm e y) (r.relabel j) ![]
        ⟨symm eq⟩ lamHead
      exact ⟨orRight two⟩
  obtain ⟨both⟩ := windows
  exact ⟨split,⟨Derivation.conjunctionLeft both⟩,⟨Derivation.conjunctionRight both⟩⟩

#print axioms exact_OpenLowRootBottom
#print axioms exact_OpenBoundRawStep
#print axioms exact_OpenLambdaRawStepClass

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepProofV2
