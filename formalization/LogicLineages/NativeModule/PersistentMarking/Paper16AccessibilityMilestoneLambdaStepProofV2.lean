module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRawStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicNeutralStepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchWitnessSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Proof of the frozen `LambdaStepOnHeadWindow`
(`Paper16AccessibilityMilestoneLambdaStepTargetsV2`; Fable D2, 28 November 2026).

A typed non-neutral carrier `x` has a least representative with head cell 2
(`lambdaHeaderOfNotNeutral`), hence a raw source `q` with head cell 2 (`headOfLeastSource`).
`exact_OpenLambdaRawStepClass` gives a bottom-shaped target or a target with head cell 2. In the
first case the target address is recognized as a bottom exactly as for bound variables
(`bottomTargetAtom`); in the second `headerLeast` keeps the head cell on the least
representative of the target, so `y` fails the neutral test, and `y` is typed at the type of `x`
because both addresses carry the same result field (`carrierRequestedType`, the finite typing
split). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.Source
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof
  (programRename equalEqn headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans sucNeZeroApply)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename makeUnary takeUnary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeDispatchWitnessSyntaxProof (typedRename)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalProbeTargets (typeCode typedAt)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalAtomicRefinementObjectTargets (packedBottomTerm)
open NumberedWindowInternalAtomicRefinementObjectChecks (exact_OpenAtomicRecognition)
open NumberedWindowInternalNeutralFactsTargets (atom direct)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof (exact_OpenPhysicalUnderlyingReports)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalLiteralAtomicAddressDecodeProof (nodeAsGuard)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralAtomicLeastShapeProof
  (bottomAtom queryAtInput exact_OpenLiteralAtomicGuardedLeastSingleton)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastKeeps)
open NumberedWindowInternalLiteralNeutralAtomProof
  (neutralSource rawHeader lambdaHeader notLambdaHeader)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne tagAccept)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (lambdaHeaderOfNotNeutral)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)
open Paper16AccessibilityMilestoneHeadRawStepProofV2 (exact_OpenLambdaRawStepClass)
open Paper16AccessibilityMilestoneBoundStepProofV2 (moveReport headOfLeastSource bottomKeyType)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem disjRename {β : Type} (P Q : Formula α) (j : α → β) :
    (P ⊔ Q).relabel j = P.relabel j ⊔ Q.relabel j := rfl

private theorem conjRename {β : Type} (P Q : Formula α) (j : α → β) :
    (P ⊓ Q).relabel j = P.relabel j ⊓ Q.relabel j := rfl

private theorem notRename {β : Type} (P : Formula α) (j : α → β) :
    (P.not).relabel j = (P.relabel j).not := rfl

private def orLeft {p q : Formula α} (d : Derivation B Γ p) : Derivation B Γ (p ⊔ q) :=
  Derivation.implicationIntroduction (Derivation.explosion
    (Derivation.implicationElimination (Derivation.hypothesis List.mem_cons_self) (addHyp d p.not)))

private def orRight {p q : Formula α} (d : Derivation B Γ q) : Derivation B Γ (p ⊔ q) :=
  Derivation.implicationIntroduction (addHyp d p.not)

/-- Case analysis on a derived disjunction. -/
theorem orCases {p q goal : Formula α} (h : D B Γ (p ⊔ q))
    (first : D B (p :: Γ) goal) (second : D B (q :: Γ) goal) : D B Γ goal := by
  obtain ⟨h⟩ := h
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  exact ⟨disjunctionElimination h (Derivation.implicationIntroduction first)
    (Derivation.implicationIntroduction second)⟩

/-- The class of a direct reduct of a lambda address, as one formula. -/
def stepClass (H : Program 2) (T : ProbeTy) (y : OTerm α) : Formula α :=
  atom bottomSource y ⊔ ((atom neutralSource y).not ⊓ typedAt H T y)

theorem stepClassRename {β : Type} (H : Program 2) (T : ProbeTy) (y : OTerm α) (j : α → β) :
    (stepClass H T y).relabel j = stepClass H T (y.relabel j) := by
  simp only [stepClass,disjRename,conjRename,notRename,atomRename,typedRename]

/-- An address whose least representative has head cell 2 fails the neutral test. -/
theorem notNeutralOfLambdaHeader (y : OTerm α)
    (head : D B Γ (unary rawHeader (numeral 2) y)) : D B Γ (atom neutralSource y).not := by
  let N : Formula α := atom neutralSource y
  have accepted : D B (N :: Γ)
      (programGraph (conjunction addressGood notLambdaHeader) (suc z) ![y]) :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨both⟩ := conjunctionRecover addressGood notLambdaHeader ![y] accepted
  have rejected : D B (N :: Γ)
      (programGraph (branch lambdaHeader (literal 1 1) (constantZero 1)) (suc z) ![y]) :=
    ⟨Derivation.conjunctionRight both⟩
  have isLambda : D B (N :: Γ) (programGraph lambdaHeader (suc z) ![y]) :=
    addOne N (tagAccept rawHeader 2 y head)
  have bad := successorBranchElim lambdaHeader (literal 1 1) (constantZero 1) (suc z) z ![y]
    isLambda rejected
  obtain ⟨clash⟩ := valueUnique (constantZero 1) (suc z) z ![y] bad (constantZeroValue ![y])
  exact ⟨Derivation.implicationIntroduction (sucNeZeroApply clash)⟩

/-- A bottom-shaped raw target admitted by the joined window, with its least report and the
address report of the target address: the target address is recognized as a bottom. -/
theorem bottomTargetAtom (s : Settings) (base : Program 2) (Tg V TV baseM : Program 1)
    (L₁ : Program 3) (stored : StoredTypeLeaf 3 1 base) (y sc st after r : OTerm α)
    (shaped : D B Γ (unary (nodeGood (literal 1 3) 1) (suc z) r))
    (rWindow : D B Γ (windowAt (joinedAuxiliaryWindow s base Tg V TV baseM) sc st r))
    (leastR : D B Γ (programGraph (guardedLeast (headerLeast L₁)) (suc after) ![sc,st,r]))
    (target : D B Γ (addressReport y sc st after)) :
    D B Γ (atom bottomSource y) := by
  apply exact_OpenLiteralRootPayload 3 1 z r z _ (nodeAsGuard 3 1 r shaped)
  intro γ l Ω fields stay len eqr _
  rcases fields with _ | ⟨f,_ | ⟨g,rest⟩⟩ <;> simp at len
  rw [atomRename]
  have eqr' : D B Ω (eqn (r.relabel l) (bottomTerm f)) := eqr
  have win := renameInto rWindow l Ω stay
  rw [windowRename] at win
  have typeEq : D B Ω (eqn (st.relabel l) f) :=
    bottomKeyType s base Tg V TV baseM stored (sc.relabel l) (st.relabel l) (r.relabel l) f
      win eqr'
  have lr := renameInto leastR l Ω stay
  simp only [programRename,tripleInputsRename,sucRelabel] at lr
  obtain ⟨sameR⟩ := eqr'
  have checked : D B Ω (unary atomicTest (suc z) (r.relabel l)) :=
    headTransport atomicTest (suc z) (bottomTerm f) (r.relabel l) ![] ⟨symm sameR⟩ (bottomAtom f)
  obtain ⟨leastSame⟩ := exact_OpenLiteralAtomicGuardedLeastSingleton (headerLeast L₁)
    (sc.relabel l) (st.relabel l) (r.relabel l) (after.relabel l) lr
    (queryAtInput (r.relabel l) (after.relabel l) checked)
  have final : D B Ω (eqn (after.relabel l) (bottomTerm f)) := ⟨trans (symm leastSame) sameR⟩
  have tgt := moveReport y sc st after l Ω stay target
  have result := rebuildAddress (y.relabel l) (sc.relabel l) (st.relabel l)
    (after.relabel l) (sc.relabel l) f (bottomTerm f) tgt ⟨refl (sc.relabel l)⟩ typeEq final
  have asShape : D B Ω (equal (y.relabel l) (packedBottomTerm (sc.relabel l) f)) := by
    rw [equalEqn]
    exact result
  obtain ⟨star⟩ := exact_OpenAtomicRecognition.2 B γ Ω (y.relabel l) (sc.relabel l) f asShape
  exact ⟨Derivation.conjunctionRight star⟩

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- `exact_OpenInstalledCarrierRequestedType` (`…BetaAddressProof`) at an arbitrary probe type:
a carrier whose result field is the code of `T` is typed at `T`. -/
theorem carrierRequestedType (A : InstalledWindow S K W) (c : Nat)
    (cases : CarrierTypingCases A c) (T : ProbeTy) (q st : OTerm α)
    (held : D (sourceBody A.presentation c) Γ (carrier A.presentation false c q))
    (reported : D (sourceBody A.presentation c) Γ (programGraph rawResult st ![q]))
    (coordinate : D (sourceBody A.presentation c) Γ (eqn st (numeral (typeCode T)))) :
    D (sourceBody A.presentation c) Γ (typedAt (chosenH A.probes W) T q) := by
  let B := sourceBody A.presentation c
  let goal := typedAt (chosenH A.probes W) T q
  apply cases α Γ q goal held
  intro σ _
  let branch := typedAt (chosenH A.probes W)
    (NumberedWindowOriginalComputabilityFormulaTargets.formulaType σ) q
  have candidate : D B (branch :: Γ) branch := ⟨Derivation.hypothesis List.mem_cons_self⟩
  by_cases code : typeCode (NumberedWindowOriginalComputabilityFormulaTargets.formulaType σ) =
      typeCode T
  · simpa only [branch,goal,typedAt,code] using candidate
  · obtain ⟨reported⟩ := reported
    obtain ⟨coordinate⟩ := coordinate
    have actual := openResult A.probes W
      (NumberedWindowOriginalComputabilityFormulaTargets.formulaType σ) B α (branch :: Γ) q st
      candidate ⟨addHyp reported branch⟩
    rw [equalEqn] at actual
    obtain ⟨actual⟩ := actual
    have conflict := trans (symm actual) (addHyp coordinate branch)
    exact ⟨Derivation.explosion (numeralNeApply _ _ code conflict)⟩

theorem exact_LambdaStepOnHeadWindow : LambdaStepOnHeadWindow := by
  intro S K W A s base Tg V baseM Vb U leaves other L₁ rawEq leastEq stored c typing σ τ α Γ x y
    goal _ typed notNeutral edge bottomCase lambdaCase
  let B := sourceBody A.presentation c
  let H := chosenH A.probes W
  let T : ProbeTy := .arrow σ τ
  have split : D B Γ (stepClass H T y) := by
    apply exact_OpenPhysicalUnderlyingReports A.scalar A.contextGuard A.typeGuard A.raw A.least
      c x y (stepClass H T y) edge
    intro β j Δ sc st before after cert q w r keep source target _ _ carrierY calls
    rw [stepClassRename]
    have typed' := renameInto typed j Δ keep
    rw [typedRename] at typed'
    have notNeutral' := renameInto notNeutral j Δ keep
    change D B Δ ((atom neutralSource x).relabel j).not at notNeutral'
    rw [atomRename] at notNeutral'
    obtain ⟨src⟩ := source
    have src' : Derivation B Δ (unary addressGood (suc z) (x.relabel j) ⊓
        (unary rawContext sc (x.relabel j) ⊓ (unary rawResult st (x.relabel j) ⊓
          unary rawLeast before (x.relabel j)))) := src
    have good : D B Δ (unary addressGood (suc z) (x.relabel j)) :=
      ⟨Derivation.conjunctionLeft src'⟩
    have resultX : D B Δ (programGraph rawResult st ![x.relabel j]) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight src'))⟩
    have leastX : D B Δ (unary rawLeast before (x.relabel j)) :=
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight src'))⟩
    have header := lambdaHeaderOfNotNeutral (x.relabel j) good notNeutral'
    have beforeHead : D B Δ (unary cellHead (numeral 2) before) :=
      takeUnary cellHead rawLeast (numeral 2) (x.relabel j) before header leastX
    have requested := openResult A.probes W T B β Δ (x.relabel j) st typed' resultX
    rw [equalEqn] at requested
    obtain ⟨row⟩ := calls
    let reports := Derivation.conjunctionRight row
    let queries := Derivation.conjunctionRight reports
    have rawAcc : D B Δ (programGraph A.raw (suc z) ![sc,st,q,w,r]) :=
      ⟨Derivation.conjunctionLeft reports⟩
    have leastQ : D B Δ (programGraph A.least (suc before) ![sc,st,q]) :=
      ⟨Derivation.conjunctionLeft queries⟩
    have leastR : D B Δ (programGraph A.least (suc after) ![sc,st,r]) :=
      ⟨Derivation.conjunctionRight queries⟩
    rw [rawEq] at rawAcc
    rw [leastEq] at leastQ leastR
    obtain ⟨hl⟩ := exact_OpenAtomicLeastReport (headerLeast L₁) sc st q before leastQ
    have headerQ : D B Δ (programGraph (headerLeast L₁) (suc before) ![sc,st,q]) :=
      ⟨Derivation.conjunctionLeft hl⟩
    have qHead := headOfLeastSource L₁ sc st q before 2 headerQ beforeHead
    obtain ⟨cls,_,rWindow⟩ := exact_OpenLambdaRawStepClass s base Tg V A.typeGuard baseM Vb U
      leaves other B β Δ sc st q w r qHead rawAcc
    obtain ⟨tg⟩ := target
    have tg' : Derivation B Δ (unary addressGood (suc z) (y.relabel j) ⊓
        (unary rawContext sc (y.relabel j) ⊓ (unary rawResult st (y.relabel j) ⊓
          unary rawLeast after (y.relabel j)))) := tg
    have resultY : D B Δ (programGraph rawResult st ![y.relabel j]) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight tg'))⟩
    have leastY : D B Δ (unary rawLeast after (y.relabel j)) :=
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight tg'))⟩
    have typedY : D B Δ (typedAt H T (y.relabel j)) :=
      carrierRequestedType A c typing T (y.relabel j) st carrierY resultY requested
    apply orCases cls
    · let E : Formula β := unary (nodeGood (literal 1 3) 1) (suc z) r
      have shaped : D B (E :: Δ) E := ⟨Derivation.hypothesis List.mem_cons_self⟩
      obtain ⟨bottom⟩ := bottomTargetAtom s base Tg V A.typeGuard baseM L₁ stored (y.relabel j)
        sc st after r shaped (addOne E rWindow) (addOne E leastR) (addOne E ⟨tg⟩)
      exact ⟨orLeft bottom⟩
    · let E : Formula β := unary cellHead (numeral 2) r
      have rHead : D B (E :: Δ) (programGraph cellHead (numeral 2) ![r]) :=
        ⟨Derivation.hypothesis List.mem_cons_self⟩
      obtain ⟨hr⟩ := exact_OpenAtomicLeastReport (headerLeast L₁) sc st r after leastR
      have headerR : D B (E :: Δ) (programGraph (headerLeast L₁) (suc after) ![sc,st,r]) :=
        addOne E ⟨Derivation.conjunctionLeft hr⟩
      have afterHead : D B (E :: Δ) (unary cellHead (numeral 2) after) :=
        exact_OpenLiteralHeaderLeastKeeps L₁ sc st r after (numeral 2) headerR rHead
      have yHeader : D B (E :: Δ) (unary rawHeader (numeral 2) (y.relabel j)) :=
        makeUnary cellHead rawLeast (numeral 2) (y.relabel j) after afterHead (addOne E leastY)
      obtain ⟨no⟩ := notNeutralOfLambdaHeader (y.relabel j) yHeader
      obtain ⟨ty⟩ := addOne E typedY
      exact ⟨orRight (Derivation.conjunctionIntroduction no ty)⟩
  obtain ⟨sp⟩ := split
  obtain ⟨first⟩ := bottomCase
  obtain ⟨second⟩ := lambdaCase
  let C : Formula α := (atom neutralSource y).not ⊓ typedAt H T y
  have both : Derivation B (C :: Γ) goal := by
    have imp := Derivation.implicationIntroduction (Derivation.implicationIntroduction second)
    have hyp : Derivation B (C :: Γ) C := Derivation.hypothesis List.mem_cons_self
    exact Derivation.implicationElimination
      (Derivation.implicationElimination (addHyp imp C) (Derivation.conjunctionRight hyp))
      (Derivation.conjunctionLeft hyp)
  exact ⟨disjunctionElimination sp (Derivation.implicationIntroduction first)
    (Derivation.implicationIntroduction both)⟩

#print axioms exact_LambdaStepOnHeadWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepProofV2
