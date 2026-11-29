module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoRowSupportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressFieldsThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalCoordinatesLiteralThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarGuardProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverFittedMemoStepSelectionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Suppliers for rows about scalar carriers on a joined window (Fable D, 27 November 2026;
lane "visible programs" of `lem:arithmetic-accessibility`). No frozen target lives here.

* `inputsTransport` — a program graph follows provable equations of all its inputs.
* `carrierWindowCases` — open a scalar carrier of an installed window whose scalar is the finite
  filter over an address scalar: its physical address report `(ctx, ty, k)`, the window report
  at those fields, and the self-least report of `k`. (The window conjunct of `fieldsValid` in
  `NumberedWindowInternalLiteralApplicationInputCoordinatesProof` and the address opening of
  `NumberedWindowInternalLiteralAtomicAddressDecodeProof`, combined.)
* `joinedWindowHalves` — the strict half, the coverage report and the covered half of a joined
  auxiliary window report.
* `baseValueAtNonAuxWindow` — at a non-auxiliary successor key the strict auxiliary window
  reports the value of its leaf (private in
  `NumberedWindowInternalLiteralJoinedLambdaChildWindowProof`; reproduced).
* `lambdaHeaderOfNotNeutral` — an address shell that fails the neutral test has raw header 2. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.SourcePresentation ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (outputTransport programRename projectionValue successorValue)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar storedTypeIn)
open NumberedWindowInternalLiteralAtomicAddressDecodeProof (nodeAsGuard)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (joinedAuxiliaryWindow selectedBiAuxCoveredWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource rawHeader neutralFromHeader)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalCoverFittedMemoStepSelectionProof (exact_OpenSelectedFittedStepCases)
open NumberedWindowInternalAuxExchangeMemoStepTargets (binaryAfter currentKey)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck)
open NumberedWindowInternalAuxWindowOpenTargets (contextStep)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxPositive strictAuxUpdate strictAuxWindow)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions
  (addressScalar shapeChecks coordinateCall)
open NumberedWindowInternalSparseCanonicalAddressFieldsThinProof (reported)
open NumberedWindowInternalSparseCanonicalCoordinatesLiteralThinProof (openTest)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)

/-- A program graph follows provable equations of all its inputs. -/
theorem inputsTransport {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} {n : Nat}
    (p : Program n) (out : OTerm α) (xs ys : Fin n → OTerm α)
    (he : ∀ i, Nonempty (Derivation body Γ (eqn (xs i) (ys i))))
    (hp : Nonempty (Derivation body Γ (programGraph p out xs))) :
    Nonempty (Derivation body Γ (programGraph p out ys)) := by
  apply graphInputTransport body α n Γ _ out xs ys _ hp
  intro i
  rw [onEquality]
  exact he i

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Open a scalar carrier: address report, window report and self-least report. -/
theorem carrierWindowCases (A : InstalledWindow S K W) (c : Nat) (Q : Program 3)
    (scalarEq : A.scalar = finiteScalar
      (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W))
    {α : Type} {Γ : List (Formula α)} (q : OTerm α) (goal : Formula α)
    (held : Nonempty (Derivation (sourceBody A.presentation c) Γ
      (carrier A.presentation false c q)))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty k : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ
        (addressReport (q.relabel j) ctx ty k)) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ (windowAt Q ctx ty k)) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ
        (programGraph A.least (suc k) ![ctx, ty, k])) →
      Nonempty (Derivation (sourceBody A.presentation c) Δ (goal.relabel j))) :
    Nonempty (Derivation (sourceBody A.presentation c) Γ goal) := by
  let body := sourceBody A.presentation c
  let cv := A.contextGuard
  let tv := A.typeGuard
  let i₀ := addressScalar cv tv Q A.least
  have qScalar : Nonempty (Derivation body Γ (programGraph A.scalar (suc z) ![q])) :=
    (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
      false c body α Γ q).mp held
  have qFinite : Nonempty (Derivation body Γ
      (programGraph (finiteScalar i₀ (finiteCodes W)) (suc z) ![q])) := by
    have h := qScalar
    rw [scalarEq] at h
    exact h
  obtain ⟨both⟩ := conjunctionRecover i₀ (storedTypeIn (finiteCodes W)) ![q] qFinite
  have qAddress : Nonempty (Derivation body Γ (unary i₀ (suc z) q)) :=
    ⟨Derivation.conjunctionLeft both⟩
  obtain ⟨parts⟩ := conjunctionRecover (shapeChecks cv tv) (coordinateCall Q A.least) ![q]
    qAddress
  obtain ⟨shape⟩ := conjunctionRecover addressGood
    (conjunction (applyUnary cv rawContext) (applyUnary tv rawResult)) ![q]
    ⟨Derivation.conjunctionLeft parts⟩
  have good : Nonempty (Derivation body Γ (unary addressGood (suc z) q)) :=
    ⟨Derivation.conjunctionLeft shape⟩
  apply exact_OpenLiteralRootPayload 3 3 z q z goal (nodeAsGuard 3 3 q good)
  intro β j Δ fs keep size _ fields
  rcases fs with _ | ⟨ctx, _ | ⟨ty, _ | ⟨k, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at size
  have good' := renameInto good j Δ keep
  have scalar' := renameInto qAddress j Δ keep
  simp only [unaryRename, sucRelabel, zRelabel] at good' scalar'
  obtain ⟨g⟩ := good'
  obtain ⟨hc⟩ := fields.1
  obtain ⟨ht⟩ := fields.2.1
  obtain ⟨hk⟩ := fields.2.2.1
  have report : Derivation body Δ (addressReport (q.relabel j) ctx ty k) :=
    Derivation.conjunctionIntroduction g (Derivation.conjunctionIntroduction hc
      (Derivation.conjunctionIntroduction ht hk))
  obtain ⟨f⟩ := reported cv tv Q A.least body β Δ (q.relabel j) ctx ty k
  obtain ⟨ok⟩ := scalar'
  let got := Derivation.implicationElimination
    (Derivation.conjunctionLeft (Derivation.implicationElimination f report)) ok
  obtain ⟨open_⟩ := openTest Q A.least body β Δ ctx ty k
  let valid := Derivation.implicationElimination (Derivation.conjunctionLeft open_)
    (Derivation.conjunctionRight (Derivation.conjunctionRight got))
  exact use β j Δ ctx ty k keep ⟨report⟩ ⟨Derivation.conjunctionLeft valid⟩
    ⟨Derivation.conjunctionRight valid⟩

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- The strict half, the coverage report and the covered half of a joined window report. -/
theorem joinedWindowHalves (s : Settings) (base : Program 2) (Tg V tv baseM : Program 1)
    (ctx ty k : OTerm α)
    (held : Nonempty (Derivation body Γ
      (windowAt (joinedAuxiliaryWindow s base Tg V tv baseM) ctx ty k))) :
    Nonempty (Derivation body Γ (windowAt (strictAuxWindow base Tg) ctx ty k)) ∧
    Nonempty (Derivation body Γ (coverageReport (measuredStrictCover V tv baseM) s ctx k)) ∧
    Nonempty (Derivation body Γ
      (windowAt (selectedBiAuxCoveredWindow s base Tg V tv baseM) ctx ty k)) := by
  obtain ⟨sealedHalf, covered⟩ :=
    (exact_OpenJoinedAuxiliaryWindow s base Tg V tv baseM ctx ty k).mp held
  obtain ⟨strict, cover⟩ :=
    (exact_OpenSealedWindow (measuredStrictCover V tv baseM) s (strictAuxWindow base Tg)
      ctx ty k).1 sealedHalf
  exact ⟨strict, cover, covered⟩

private theorem baseValueAtNonAuxStep (base : Program 2) (G : Program 1)
    (ctx prior ty old : OTerm α)
    (notAux : Nonempty (Derivation body Γ (unary termShape z (suc prior))))
    (step : Nonempty (Derivation body Γ
      (contextStep (strictAuxUpdate base G) (suc ty) prior old ctx))) :
    Nonempty (Derivation body Γ (programGraph base (suc ty) ![ctx, suc prior])) := by
  let raw := suc prior
  let tape : Fin 4 → OTerm α := ![prior, old, ctx, z]
  have key : Nonempty (Derivation body Γ (programGraph currentKey raw tape)) :=
    unaryGraph .succ (.projection 0) raw prior tape (successorValue ![prior])
      (projectionValue 0 tape)
  have rejected := unaryGraph termShape currentKey z raw tape notAux key
  have picked := zeroBranchElim shapeCheck (binaryAfter base (.projection 2) currentKey)
    (strictAuxPositive G) (suc ty) tape rejected step
  apply compositionRecover base ![.projection 2, currentKey] (suc ty) tape ![ctx, raw] picked
  intro i
  exact Fin.cases (projectionValue 2 tape) (Fin.cases key (fun k => Fin.elim0 k)) i

/-- At a non-auxiliary successor key the strict auxiliary window reports its leaf's value. -/
theorem baseValueAtNonAuxWindow (base : Program 2) (G : Program 1) (ctx prior ty : OTerm α)
    (notAux : Nonempty (Derivation body Γ (unary termShape z (suc prior))))
    (held : Nonempty (Derivation body Γ (windowAt (strictAuxWindow base G) ctx ty (suc prior)))) :
    Nonempty (Derivation body Γ (programGraph base (suc ty) ![ctx, suc prior])) := by
  let goal := programGraph base (suc ty) ![ctx, suc prior]
  apply exact_OpenSelectedFittedStepCases base G prior ctx ty goal held
  intro β j Δ old keep step
  simp only [goal, programRename, binaryInputsRename, sucRelabel]
  have noAux := renameInto notAux j Δ keep
  simp only [unaryRename, zRelabel, sucRelabel] at noAux
  exact baseValueAtNonAuxStep base G (ctx.relabel j) (prior.relabel j) (ty.relabel j) old
    noAux step

/-- An address shell that fails the neutral test has raw header 2. -/
theorem lambdaHeaderOfNotNeutral (x : OTerm α)
    (good : Nonempty (Derivation body Γ (unary addressGood (suc z) x)))
    (notNeutral : Nonempty (Derivation body Γ (atom neutralSource x).not)) :
    Nonempty (Derivation body Γ (unary rawHeader (numeral 2) x)) := by
  apply programCases rawHeader ![x] _
  intro β j Δ h keep head
  rw [unaryRename, numeralRename]
  rw [inputsRename] at head
  have good' := renameInto good j Δ keep
  rw [unaryRename, sucRelabel, zRelabel] at good'
  have notNeutral' := renameInto notNeutral j Δ keep
  change Nonempty (Derivation body Δ ((atom neutralSource x).relabel j).not) at notNeutral'
  rw [atomRename] at notNeutral'
  let same : Formula β := eqn h (numeral 2)
  apply byCases same
  · exact outputTransport rawHeader h (numeral 2) ![x.relabel j]
      ⟨Derivation.hypothesis List.mem_cons_self⟩ (addOne same head)
  · have differs : Nonempty (Derivation body (same.not :: Δ) same.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have neutral : Nonempty (Derivation body (same.not :: Δ)
        (atom neutralSource (x.relabel j))) :=
      neutralFromHeader (x.relabel j) h (addOne same.not good') (addOne same.not head)
        (equalityReject h (numeral 2) differs)
    obtain ⟨no⟩ := addOne same.not notNeutral'
    obtain ⟨neutral⟩ := neutral
    exact ⟨Derivation.explosion (Derivation.implicationElimination no neutral)⟩

#print axioms inputsTransport
#print axioms carrierWindowCases
#print axioms joinedWindowHalves
#print axioms baseValueAtNonAuxWindow
#print axioms lambdaHeaderOfNotNeutral

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
