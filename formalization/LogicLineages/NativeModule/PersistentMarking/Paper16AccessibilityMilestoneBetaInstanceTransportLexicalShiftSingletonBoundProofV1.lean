module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof (compareCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass interchangeColumn)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1 (exact_InterchangeBoundIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1 (exact_MatrixPassRetape)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1 (exact_MatrixRawConsCongruence)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsTargetsV1 (ShiftSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingletonNonhitsProofV1 (exact_OpenMatrixShiftSingletonNonhits)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitProofV1 (exact_OpenLexicalShiftSingletonHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def namedCongr (ty : OTerm α) {i j : OTerm α} (same : Derivation B Γ (eqn i j)) :
    Derivation B Γ (eqn (namedTerm 1 ty i) (namedTerm 1 ty j)) :=
  exact_MatrixRawConsCongruence (refl _) (exact_MatrixRawConsCongruence (refl ty)
    (exact_MatrixRawConsCongruence same (refl z)))

private theorem point (F Decl TV HV : Program 1) (arg offset step depth ty index li lo ri ro : OTerm α)
    (valid : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg)) :
    D B Γ (interchangeColumn true matrixShiftBound (boundInstance (lexicalInstanceShift F Decl TV HV))
      (boundInstance (lexicalInstanceShift F Decl TV HV)) matrixShiftBound (namedTerm 1 ty index)
      step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z depth li lo ri ro) := by
  let H := lexicalInstanceShift F Decl TV HV
  let low := OrdinaryArithmetic.addTerm offset depth
  let premise := (matrixPass true matrixShiftBound step z depth (namedTerm 1 ty index) li ⊓
      matrixPass true (boundInstance H) arg (OrdinaryArithmetic.addTerm offset step) depth li lo) ⊓
    (matrixPass true (boundInstance H) arg offset depth (namedTerm 1 ty index) ri ⊓
      matrixPass true matrixShiftBound step z depth ri ro)
  let Δ := premise :: Γ
  have held : Derivation B Δ premise := Derivation.hypothesis List.mem_cons_self
  have actual : ShiftSingletonRuns H B Δ arg offset step depth ty index li lo ri ro :=
    ⟨⟨Derivation.conjunctionLeft (Derivation.conjunctionLeft held)⟩,
      ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft held)⟩,
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight held)⟩,
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight held)⟩⟩
  have move (p : Formula α) : ShiftSingletonRuns H B (p :: Δ) arg offset step depth ty index li lo ri ro :=
    ⟨withHyp actual.leftInner p,withHyp actual.leftOuter p,withHyp actual.rightInner p,withHyp actual.rightOuter p⟩
  have result : D B Δ (eqn lo ro) := by
    apply compareCases index low (eqn lo ro)
    · exact (exact_OpenMatrixShiftSingletonNonhits H B α _ arg offset step depth ty index li lo ri ro
        (move (ltF index low))).1 ⟨Derivation.hypothesis List.mem_cons_self⟩
    · let p := eqn index low
      let Θ := p :: Δ
      have same : Derivation B Θ p := Derivation.hypothesis List.mem_cons_self
      have codes : D B Θ (eqn (namedTerm 1 ty index) (namedTerm 1 ty low)) := ⟨namedCongr ty same⟩
      have original := move p
      exact exact_OpenLexicalShiftSingletonHit F Decl TV HV B α Θ arg offset step depth ty li lo ri ro
        (withHyp (withHyp valid premise) p)
        ⟨exact_MatrixPassRetape true matrixShiftBound B α Θ step z depth _ _ li codes original.leftInner,
          original.leftOuter,
          exact_MatrixPassRetape true (boundInstance H) B α Θ arg offset depth _ _ ri codes original.rightInner,
          original.rightOuter⟩
    · exact (exact_OpenMatrixShiftSingletonNonhits H B α _ arg offset step depth ty index li lo ri ro
        (move (ltF low index))).2 ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact result.map Derivation.implicationIntroduction

theorem exact_OpenLexicalShiftSingletonBound : OpenLexicalShiftSingletonBound := by
  intro F Decl TV HV B α Γ arg offset step H valid
  apply exact_InterchangeBoundIntro matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
    step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z
  intro β j Δ v keep
  have validJ := renameInto valid j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at validJ
  have shape : NumberedWindowInternalLiteralSingletonBoundOpenRowsProof.boundTerm (v 0) (v 1) = namedTerm 1 (v 0) (v 1) := rfl
  rw [shape]
  simpa only [zRelabel,addRelabel] using point F Decl TV HV (arg.relabel j) (offset.relabel j) (step.relabel j)
    (v 2) (v 0) (v 1) (v 3) (v 4) (v 5) (v 6) validJ

#print axioms exact_OpenLexicalShiftSingletonBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonBoundProofV1
