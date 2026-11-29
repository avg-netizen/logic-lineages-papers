module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen targets SHA-256 `8a58b0bec10e26bd6ddd349de1a617b6a8618047a003b082954935aea0b2bba7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchElim zeroBranchIntro successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue programRename valueUnique)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal afterPredecessor predOne)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
  (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lexicalTypeUnique (P : LexicalPrograms) (ctx raw left right : OTerm α)
    (leftReport : D B Γ (lexicalReport P ctx raw left))
    (rightReport : D B Γ (lexicalReport P ctx raw right)) :
    D B Γ (eqn left right) := by
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
    ctx raw left (eqn left right) leftReport
  intro β j Δ _ _ keep first
  have second := renameInto rightReport j Δ keep
  rw [lexicalReportRename] at second
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (ctx.relabel j) (raw.relabel j) (right.relabel j) ((eqn left right).relabel j) second
  intro γ k Θ _ _ stay next
  have old := renameInto first.2.2.1 k Θ stay
  simp only [unaryRename] at old
  simp only [eqnRelabel]
  exact valueUnique P.annotation ((left.relabel j).relabel k) ((right.relabel j).relabel k)
    ![(raw.relabel j).relabel k] old next.2.2.1

theorem exact_CoherentLexicalWindowTypeUnique : CoherentLexicalWindowTypeUnique := by
  intro s F Decl DA R TV HV M P V headers B α Γ ctx raw t u left right
  let old := lexicalFormer s F Decl DA R TV HV
  exact lexicalTypeUnique P ctx raw t u
    (exact_CoherentWindowErasure s F Decl DA R HV V TV M old headers B α Γ ctx t raw left)
    (exact_CoherentWindowErasure s F Decl DA R HV V TV M old headers B α Γ ctx u raw right)

private theorem retapeType (P : Program 3) (ctx t u raw value : OTerm α)
    (same : D B Γ (eqn t u)) (h : D B Γ (programGraph P value ![ctx,t,raw])) :
    D B Γ (programGraph P value ![ctx,u,raw]) :=
  inputsTransport P value ![ctx,t,raw] ![ctx,u,raw]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (Fin.cases ⟨refl _⟩ (fun j => Fin.elim0 j))) i) h

private theorem rejectsOtherType (Q : Program 3) (unique : OpenWindowTypeUnique Q)
    (ctx raw t u : OTerm α) (typed : D B Γ (windowAt Q ctx u raw))
    (different : D B Γ (eqn t u).not) :
    D B Γ (windowAt Q ctx t raw).not := by
  let test := windowAt Q ctx t raw
  obtain ⟨separate⟩ := withHyp different test
  obtain ⟨same⟩ := unique B α (test :: Γ) ctx raw t u
    ⟨Derivation.hypothesis List.mem_cons_self⟩ (withHyp typed test)
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationElimination separate same)⟩

theorem exact_GuardedChildLeastStableAtEveryType : GuardedChildLeastStableAtEveryType := by
  intro Q L E unique stable B α Γ ctx ty left right candidate value leftW rightW arc held
  let G := guardedChildLeast Q L
  let eq := eqn candidate ty
  let sourceTape : Fin 3 → OTerm α := ![ctx,ty,left]
  let targetTape : Fin 3 → OTerm α := ![ctx,ty,right]
  apply formulaCases eq _
  · let Δ := eq :: Γ
    have same : D B Δ eq := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have run := retapeType G ctx candidate ty left value same (withHyp held eq)
    have opened := successorBranchElim (normalize Q) (constantZero 3) L value z sourceTape
      (normalizeAccept Q sourceTape (withHyp leftW eq)) run
    have moved : D B Δ (programGraph L value targetTape) :=
      stable B α Δ ctx ty left right value (withHyp arc eq) opened
    have checked := successorBranchIntro (normalize Q) (constantZero 3) L value z targetTape
      (normalizeAccept Q targetTape (withHyp rightW eq)) moved
    exact retapeType G ctx ty candidate right value (same.map ID1Completion.InternalTagArithmeticSupportProof.symm) checked
  · let Δ := eq.not :: Γ
    let tapeX : Fin 3 → OTerm α := ![ctx,candidate,left]
    let tapeY : Fin 3 → OTerm α := ![ctx,candidate,right]
    have different : D B Δ eq.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have noX := rejectsOtherType Q unique ctx left candidate ty (withHyp leftW eq.not) different
    have noY := rejectsOtherType Q unique ctx right candidate ty (withHyp rightW eq.not) different
    have none := zeroBranchElim (normalize Q) (constantZero 3) L value tapeX
      (normalizeReject Q tapeX noX) (withHyp held eq.not)
    have zero := valueUnique (constantZero 3) z value tapeX (constantZeroValue tapeX) none
    exact zeroBranchIntro (normalize Q) (constantZero 3) L value tapeY
      (normalizeReject Q tapeY noY) (outputTransport (constantZero 3) z value tapeY zero (constantZeroValue tapeY))

private theorem typedRead (G : Program 3) (ty : Nat) (ctx seed value : OTerm α)
    (seen : D B Γ (programGraph (typedChildLeast G ty) value ![ctx,seed])) :
    D B Γ (programGraph G value ![ctx,numeral ty,seed]) := by
  let xs : Fin 2 → OTerm α := ![ctx,seed]
  apply compositionRecover G ![.projection 0,literal 2 ty,.projection 1]
    value xs ![ctx,numeral ty,seed] seen
  exact fun i => Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j))) i

private theorem typedCall (G : Program 3) (ty : Nat) (ctx seed value : OTerm α)
    (seen : D B Γ (programGraph G value ![ctx,numeral ty,seed])) :
    D B Γ (programGraph (typedChildLeast G ty) value ![ctx,seed]) := by
  let xs : Fin 2 → OTerm α := ![ctx,seed]
  apply compositionValue G ![.projection 0,literal 2 ty,.projection 1]
    value xs ![ctx,numeral ty,seed] seen
  exact fun i => Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j))) i

private theorem makeAddress (G : Program 3) (ty : Nat) (ctx seed k : OTerm α)
    (seen : D B Γ (programGraph (typedChildLeast G ty) (suc k) ![ctx,seed])) :
    D B Γ (programGraph (typedChildAddress G ty) (addressTerm ctx (numeral ty) k) ![ctx,seed]) := by
  let xs : Fin 2 → OTerm α := ![ctx,seed]
  have pred : D B Γ (programGraph predOne k ![suc k]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have result : D B Γ (programGraph (afterPredecessor (typedChildLeast G ty)) k xs) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro i
    obtain rfl := Fin.eq_zero i
    exact seen
  apply compositionValue addressEmitter ![.projection 0,literal 2 ty,afterPredecessor (typedChildLeast G ty)]
    (addressTerm ctx (numeral ty) k) xs ![ctx,numeral ty,k] (addressGraph ctx (numeral ty) k)
  exact fun i => Fin.cases (projectionValue 0 xs)
    (Fin.cases (literalGraph ty xs) (Fin.cases result (fun j => Fin.elim0 j))) i

set_option maxHeartbeats 700000 in
theorem exact_ChildAddressRespectsTypedMemoEdge : ChildAddressRespectsTypedMemoEdge := by
  intro Q L E unique stable types
  let G := guardedChildLeast Q L
  induction types with
  | nil =>
    intro B α Γ ctx ty left right value leftW rightW arc held
    have empty : D B Γ (programGraph (constantZero 2) value ![ctx,left]) := by
      simpa only [G,childAddress] using held
    have same := valueUnique (constantZero 2) z value ![ctx,left] (constantZeroValue ![ctx,left]) empty
    simpa only [G,childAddress] using
      outputTransport (constantZero 2) z value ![ctx,right] same (constantZeroValue ![ctx,right])
  | cons candidate rest ih =>
    intro B α Γ ctx ty left right value leftW rightW arc held
    let head := typedChildLeast G candidate
    let tail := childAddress G rest
    let addr := typedChildAddress G candidate
    apply optionGraphCases head ![ctx,left] _
    · intro β j Δ keep none
      rw [binaryInputsRename] at none
      simp only [programRename,binaryInputsRename]
      let c := ctx.relabel j
      let t := ty.relabel j
      let a := left.relabel j
      let b := right.relabel j
      let out := value.relabel j
      have moves := renameInto arc j Δ keep
      rw [edgeRename] at moves
      have s := renameInto leftW j Δ keep
      have d := renameInto rightW j Δ keep
      simp only [windowRename] at s d
      have source := renameInto held j Δ keep
      simp only [programRename,binaryInputsRename] at source
      have x := typedRead G candidate c a z none
      have y := exact_GuardedChildLeastStableAtEveryType Q L E unique stable B β Δ c t a b
        (numeral candidate) z s d moves x
      have noneR := typedCall G candidate c b z y
      have later := zeroBranchElim head tail addr out ![c,a] none source
      exact zeroBranchIntro head tail addr out ![c,b] noneR (ih B β Δ c t a b out s d moves later)
    · intro β j Δ least keep found
      rw [binaryInputsRename] at found
      simp only [programRename,binaryInputsRename]
      let c := ctx.relabel j
      let t := ty.relabel j
      let a := left.relabel j
      let b := right.relabel j
      let out := value.relabel j
      have moves := renameInto arc j Δ keep
      rw [edgeRename] at moves
      have s := renameInto leftW j Δ keep
      have d := renameInto rightW j Δ keep
      simp only [windowRename] at s d
      have source := renameInto held j Δ keep
      simp only [programRename,binaryInputsRename] at source
      have x := typedRead G candidate c a (suc least) found
      have y := exact_GuardedChildLeastStableAtEveryType Q L E unique stable B β Δ c t a b
        (numeral candidate) (suc least) s d moves x
      have rightCall := typedCall G candidate c b (suc least) y
      have readX := successorBranchElim head tail addr out least ![c,a] found source
      let report := addressTerm c (numeral candidate) least
      have eq := valueUnique addr report out ![c,a] (makeAddress G candidate c a least found) readX
      have exactR := outputTransport addr report out ![c,b] eq (makeAddress G candidate c b least rightCall)
      exact successorBranchIntro head tail addr out least ![c,b] rightCall exactR

#print axioms exact_CoherentLexicalWindowTypeUnique
#print axioms exact_GuardedChildLeastStableAtEveryType
#print axioms exact_ChildAddressRespectsTypedMemoEdge

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1
