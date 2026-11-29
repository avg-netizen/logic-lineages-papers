module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowRowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxWindowOpenQueryProof
import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowThinTableProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoAuxParentProof
import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowParentProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Inspect the typed children before simultaneous substitution.
Frozen target SHA-256 `a78b7ffc60d7e2b6cc8ffdd986f954f05ec6ad1c3abd6138a691fc7921c14b1a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalControlGraphSupportProof (zeroSuccessorCases programRename valueUnique headTransport)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalAuxWindowOpenQueryProof (exact_OpenIntrinsicQuery)
open NumberedWindowInternalAuxWindowMemoTargets (selectedIntrinsic)
open NumberedWindowInternalStrictAuxWindowThinTableProof (sameContext)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open NumberedWindowInternalStrictAuxWindowParentProof (exact_OpenStrictAuxWindowParent)
open NumberedWindowInternalLiteralSyntaxMemoWindowRowProof (zeroRow exact_OpenContextWindowRow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow coveredUpdate contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport coverStepFacts)
open NumberedWindowInternalLiteralCoveredMemoAuxParentProof (exact_OpenCoveredMemoAuxParent)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private abbrev F (p : Formula α) := Nonempty (Derivation B Γ p)

private theorem atRaw (P : Program 3) (out x y q r : OTerm α)
    (same : F (B := B) (Γ := Γ) (eqn q r)) (old : G B Γ P out ![x,y,q]) :
    G B Γ P out ![x,y,r] :=
  inputsTransport P out ![x,y,q] ![x,y,r]
    (fun i => Fin.cases ⟨refl x⟩ (Fin.cases ⟨refl y⟩ (Fin.cases same (fun j => Fin.elim0 j))) i) old

private theorem successorReports (C : Program 3) (s : Settings) (base : Program 2) (T V : Program 1)
    (ctx ty prior : OTerm α)
    (held : F (B := B) (Γ := Γ) (windowAt (coveredMemoWindow C s base T V) ctx ty (suc prior))) :
    F (B := B) (Γ := Γ) (coverageReport C s ctx (suc prior) ⊓ unary V (suc z) (suc prior)) := by
  apply exact_OpenContextWindowRow (coveredUpdate C s base T V) ctx prior ty _ held
  intro β j Δ old _ _ row
  simp only [conjunctionRename,coverageReport,programRename,tripleInputsRename,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.unaryRename,sucRelabel,zRelabel]
  obtain ⟨data⟩ := coverStepFacts C s base T V (prior.relabel j) old (ctx.relabel j) (ty.relabel j) row
  exact ⟨.conjunctionIntroduction (.conjunctionLeft data) (.conjunctionLeft (.conjunctionRight data))⟩

theorem exact_CoveredMemoWindowReports : CoveredMemoWindowReports := by
  intro C s base T V B α Γ ctx ty raw held
  let R := coveredUpdate C s base T V
  let W := coveredMemoWindow C s base T V
  let goal := coverageReport C s ctx raw ⊓ unary V (suc z) raw
  have proof : F (B := B) (Γ := Γ) goal := by
    apply zeroSuccessorCases Γ raw goal
    · let q := eqn raw z
      have equal : F (B := B) (Γ := q :: Γ) q := ⟨.hypothesis List.mem_cons_self⟩
      have old := held.map (fun h => addHyp h q)
      have typed := atRaw W (suc z) ctx ty raw z equal old
      have run := (exact_OpenIntrinsicQuery (selectedIntrinsic R) B α (q :: Γ) ctx ty z).mp typed
      have bad := (sameContext R (suc ty) ctx z).mp run
      obtain ⟨falseOutput⟩ := valueUnique (scratchRow (constantZero 2) R) (suc ty) z ![z,ctx,z]
        bad (zeroRow R ctx)
      exact ⟨.explosion (sucNeZeroApply falseOutput)⟩
    · intro β j Δ prior keep equal
      have measured := renameInto held j Δ keep
      rw [windowRename] at measured
      let c := ctx.relabel j
      let t := ty.relabel j
      let q := raw.relabel j
      have upon := atRaw W (suc z) c t q (suc prior) equal measured
      obtain ⟨record⟩ := successorReports C s base T V c t prior upon
      simp only [goal,conjunctionRename,coverageReport,programRename,tripleInputsRename,
        NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.unaryRename,sucRelabel,zRelabel]
      have original := atRaw (conjunction contextPresent (ownSeed C s)) (suc z) c z
        (suc prior) q (equal.map symm) ⟨.conjunctionLeft record⟩
      have valid := headTransport V (suc z) (suc prior) q Fin.elim0
        (equal.map symm) ⟨.conjunctionRight record⟩
      exact ⟨.conjunctionIntroduction (Classical.choice original) (Classical.choice valid)⟩
  obtain ⟨both⟩ := proof
  exact ⟨⟨.conjunctionLeft both⟩,⟨.conjunctionRight both⟩⟩

theorem exact_JoinedAuxiliaryChildren : JoinedAuxiliaryChildren := by
  intro s base T V TV baseM B α Γ ctx dom cod fn arg Q Va held
  let C := measuredStrictCover V TV baseM
  let strict := strictAuxWindow base T
  let raw := auxiliaryTerm dom cod fn arg
  obtain ⟨sealed,covered⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx cod raw).mp held
  have openStrict := ((exact_OpenSealedWindow C s strict ctx cod raw).1 sealed).1
  obtain ⟨typed⟩ := exact_OpenStrictAuxWindowParent base T B α Γ ctx dom cod fn arg openStrict
  obtain ⟨actual⟩ := exact_OpenCoveredMemoAuxParent C s base T Va ctx cod dom cod fn arg covered
  let pair := Derivation.conjunctionRight (Derivation.conjunctionRight actual)
  let f := Derivation.conjunctionLeft pair
  let a := Derivation.conjunctionRight pair
  have fnMemo : F (B := B) (Γ := Γ) (windowAt (coveredMemoWindow C s base T Va) ctx (rawCons dom cod) fn) :=
    ⟨.conjunctionLeft f⟩
  have argMemo : F (B := B) (Γ := Γ) (windowAt (coveredMemoWindow C s base T Va) ctx dom arg) :=
    ⟨.conjunctionLeft a⟩
  have fnCover := (exact_CoveredMemoWindowReports C s base T Va B α Γ ctx (rawCons dom cod) fn fnMemo).1
  have argCover := (exact_CoveredMemoWindowReports C s base T Va B α Γ ctx dom arg argMemo).1
  have fnStrict := (exact_OpenSealedWindow C s strict ctx (rawCons dom cod) fn).2
    ⟨.conjunctionLeft (.conjunctionRight typed)⟩ fnCover
  have argStrict := (exact_OpenSealedWindow C s strict ctx dom arg).2
    ⟨.conjunctionRight (.conjunctionRight typed)⟩ argCover
  exact ⟨(exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx (rawCons dom cod) fn).mpr ⟨fnStrict,fnMemo⟩,
    (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx dom arg).mpr ⟨argStrict,argMemo⟩,
    ⟨.conjunctionRight f⟩, ⟨.conjunctionRight a⟩⟩

#print axioms exact_CoveredMemoWindowReports
#print axioms exact_JoinedAuxiliaryChildren

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
