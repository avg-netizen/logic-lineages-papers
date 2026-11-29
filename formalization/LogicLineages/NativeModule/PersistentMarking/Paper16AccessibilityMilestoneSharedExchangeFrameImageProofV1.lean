module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEdgeObserversProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Frozen target SHA-256 `adf1a9e572fa7883026bef771b2fa02149ffa18373d6dbbf384ff74bfdf8a719`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (unaryObserver exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralEdgeObserversProof (exact_OpenInstalledObserver)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxExchange)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoBase exact_OpenDualContextMemoReverse)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseScalarEdge (edge4)
open Paper16AccessibilityMilestoneSharedExchangeBoundProofV1 (exact_OpenStructuralMemoNonAuxExchange)
open Paper16AccessibilityMilestoneSharedExchangeFrameImageTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachProofV1
  (exact_OpenActualJoinedStructuralNonAuxAttach)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageKeep)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1 (exact_OpenExchangeMatrixImages)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeColumnGuards)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionMap)

attribute [local irreducible] programGraph

set_option maxHeartbeats 650000 in
theorem exact_OpenStructuralNonAuxFrameImageEdge : OpenStructuralNonAuxFrameImageEdge := by
  intro s base F Decl T V TV HV fallback B α Γ input depth src dst ty a b left right measure
    Va H Pex X baseM Q E edge nonAux leftImage rightImage positive positiveBack
    leftShape leftSyntax rightSyntax leftValid rightValid measureLeft leftWindow rightWindow
  let Base := joinedBiAuxBase s X base T V TV baseM
  let plain := edge4 (selectedBiAuxExchange s X V TV baseM) Q
  have baseArc := exact_OpenDualContextMemoBase Base (typedMemoStage Base) B α Γ src ty a b edge
  have shapeKeeps := exact_OpenInstalledObserver plain childGuardObservers
    (unaryObserver termShape) (by simp [childGuardObservers])
  have nonAuxB : D B Γ (unary termShape z b) :=
    exact_OpenUnaryObserverElim termShape src ty b z
      (shapeKeeps B α Γ src ty a b z baseArc (exact_OpenUnaryObserverIntro termShape src ty a z nonAux))
  have reverse := (exact_JoinedStructuralLeastLaws s Pex base T V TV fallback).1
  have backEdge := exact_OpenDualContextMemoReverse Base (typedMemoStage Base) reverse B α Γ src ty a b edge
  have direct := exact_OpenStructuralMemoNonAuxExchange s Pex base T V TV baseM B α Γ src ty a b nonAux edge
  have backward := exact_OpenStructuralMemoNonAuxExchange s Pex base T V TV baseM B α Γ src ty b a nonAuxB backEdge
  let S := imageSyntax Pex true
  obtain ⟨syntaxA,syntaxB,rawAB⟩ :=
    (exact_OpenExchangeColumnGuards true S Pex.head Pex.declaration rawExchangeBag B α Γ a b).mp direct
  have rawBA :=
    ((exact_OpenExchangeColumnGuards true S Pex.head Pex.declaration rawExchangeBag B α Γ b a).mp backward).2.2
  have forwardImage := exact_OpenExchangeMatrixImages Pex true B α Γ a b input depth left right
    syntaxA syntaxB rawAB leftImage rightImage
  have reverseImage := exact_OpenExchangeMatrixImages Pex true B α Γ b a input depth right left
    syntaxB syntaxA rawBA rightImage leftImage
  let same := eqn left right
  let final := acceptEdge E dst ty left right
  let forwards := programGraph (imageExchange Pex true) (suc z) ![left,right]
  let backwards := programGraph (imageExchange Pex true) (suc z) ![right,left]
  have equalBranch : D B (same :: Γ) (same ⊔ final) :=
    exact_ExchangeDisjunctionLeft B α (same :: Γ) same final ⟨.hypothesis List.mem_cons_self⟩
  have moveBranch : D B (forwards :: Γ) (same ⊔ final) := by
    have turn := exchangeImageKeep (forwards :: Γ) (fun _ held => List.mem_cons_of_mem _ held) reverseImage
    apply exact_ExchangeDisjunctionMap B α (forwards :: Γ) (eqn right left) backwards same final _ _ turn
    · exact ⟨symm (.hypothesis List.mem_cons_self)⟩
    · have inherit (φ : Formula α) (hφ : D B Γ φ) : D B (backwards :: forwards :: Γ) φ :=
        exchangeImageKeep _ (fun _ held => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held)) hφ
      have rawLeft : D B (backwards :: forwards :: Γ) forwards :=
        ⟨.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have rawRight : D B (backwards :: forwards :: Γ) backwards := ⟨.hypothesis List.mem_cons_self⟩
      exact exact_OpenActualJoinedStructuralNonAuxAttach s Pex base T V TV fallback
        B α (backwards :: forwards :: Γ) dst ty left right measure
        (inherit _ positive) (inherit _ positiveBack) (inherit _ leftShape) rawLeft rawRight
        (inherit _ leftSyntax) (inherit _ rightSyntax) (inherit _ leftValid) (inherit _ rightValid)
        (inherit _ measureLeft) (inherit _ leftWindow) (inherit _ rightWindow)
  obtain ⟨branches⟩ := forwardImage
  obtain ⟨equalBranch⟩ := equalBranch
  obtain ⟨moveBranch⟩ := moveBranch
  exact ⟨disjunctionElimination branches (.implicationIntroduction equalBranch) (.implicationIntroduction moveBranch)⟩

#print axioms exact_OpenStructuralNonAuxFrameImageEdge

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameImageProofV1
