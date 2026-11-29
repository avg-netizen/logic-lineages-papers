module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArgumentShiftExchangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 `87915cda02ca6aa881ae05d356d60e3f98e9928ba926565253059cdbcc5880ac`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans symm addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc sucRelabel z zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof (compareCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneArgumentShiftExchangeProofV1 (exact_OpenInstalledShiftRawExchange)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
  (exact_OpenLexicalShiftCases exact_OpenLexicalShiftNeutralAtZero)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1
  (imageRelation BoundMatrixRelationAt MatrixRelationCongruence)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairTape exchangeImageGraphRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
  (ExchangeImagePrograms imageExchange imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem finish (H : Program 2) (R : Bool → Program 2) (a b depth ty idx x y l r : OTerm α)
    (one : G B Γ (boundInstance H) (suc l) ![a,depth,boundTerm ty idx])
    (two : G B Γ (boundInstance H) (suc r) ![b,depth,boundTerm ty idx])
    (read₁ : D B Γ (matrixColumnReport true (boundInstance H) a depth (boundTerm ty idx) x))
    (read₂ : D B Γ (matrixColumnReport true (boundInstance H) b depth (boundTerm ty idx) y))
    (related : D B Γ (imageRelation R true l r)) :
    D B Γ (imageRelation R true x y) := by
  let F := boundInstance H
  let raw := boundTerm ty idx
  have same₁ := exact_EqualMatrixColumns true F B α Γ a depth raw raw l x ⟨refl raw⟩
    (exact_MatrixValueAtBound F B α Γ a depth ty idx l one) read₁
  have same₂ := exact_EqualMatrixColumns true F B α Γ b depth raw raw r y ⟨refl raw⟩
    (exact_MatrixValueAtBound F B α Γ b depth ty idx r two) read₂
  exact exchangeImagePairTape (R true) l r x y (suc z) same₁ same₂ related

private theorem relationRename {β : Type} (R : Bool → Program 2) (x y : OTerm α) (j : α → β) :
    (imageRelation R true x y).relabel j = imageRelation R true (x.relabel j) (y.relabel j) := by
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel]

private theorem withShifts (F Decl TV HV : Program 1) (a b depth : OTerm α) (goal : Formula α)
    (sa : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) a))
    (sb : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) b))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (l r : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ (lexicalInstanceShift F Decl TV HV) (suc l) ![a.relabel j,depth.relabel j] →
      G B Δ (lexicalInstanceShift F Decl TV HV) (suc r) ![b.relabel j,depth.relabel j] →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_OpenLexicalShiftCases F Decl TV HV B α Γ a depth goal sa
  intro β j Δ l keep left
  have sv := renameInto sb j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at sv
  apply exact_OpenLexicalShiftCases F Decl TV HV B β Δ (b.relabel j) (depth.relabel j) (goal.relabel j) sv
  intro γ k Θ r stay right
  have before := renameInto left k Θ stay
  simp only [programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] at before
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Θ (l.relabel k) r (keepsComp Γ Δ Θ j k keep stay) before
    (by simpa only [Term.relabel_relabel] using right)

private theorem boundPair (F Decl TV HV : Program 1) (P : ExchangeImagePrograms) (R : Bool → Program 2)
    (laws : MatrixRelationCongruence R) (rawLaw : ContainsRawBothWays R (imageExchange P true))
    (a b depth ty idx x y : OTerm α)
    (sa : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) a))
    (sb : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) b))
    (va : D B Γ (unary (imageSyntax P true) (suc z) a))
    (vb : D B Γ (unary (imageSyntax P true) (suc z) b))
    (direct : G B Γ (imageExchange P true) (suc z) ![a,b])
    (back : G B Γ (imageExchange P true) (suc z) ![b,a])
    (one : D B Γ (matrixColumnReport true (boundInstance (lexicalInstanceShift F Decl TV HV))
      a depth (boundTerm ty idx) x))
    (two : D B Γ (matrixColumnReport true (boundInstance (lexicalInstanceShift F Decl TV HV))
      b depth (boundTerm ty idx) y)) : D B Γ (imageRelation R true x y) := by
  let H := lexicalInstanceShift F Decl TV HV
  let U := lexicalInstanceSyntax F Decl TV HV
  let goal := imageRelation R true x y
  apply compareCases idx depth goal
  · let before := ltF idx depth
    let Δ := before :: Γ
    let raw := boundTerm ty idx
    have knownBefore : D B Δ before := ⟨.hypothesis List.mem_cons_self⟩
    exact finish H R a b depth ty idx x y raw raw
      ((exact_OpenLexicalSingletonRuns H B α Δ a depth ty idx).1 knownBefore)
      ((exact_OpenLexicalSingletonRuns H B α Δ b depth ty idx).1 knownBefore)
      (withHyp one before) (withHyp two before) (laws.equal true B α Δ raw raw ⟨refl raw⟩)
  · let atDepth := eqn idx depth
    let Δ := atDepth :: Γ
    have equal : D B Δ atDepth := ⟨.hypothesis List.mem_cons_self⟩
    apply withShifts F Decl TV HV a b depth goal (withHyp sa atDepth) (withHyp sb atDepth)
    intro β j Θ l r keep shiftL shiftR
    let a' := a.relabel j
    let b' := b.relabel j
    let d := depth.relabel j
    let t := ty.relabel j
    let k := idx.relabel j
    have all : ∀ p ∈ Γ, p.relabel j ∈ Θ := fun p hp => keep p (List.mem_cons_of_mem atDepth hp)
    have atIndex := renameInto equal j Θ keep
    simp only [atDepth,eqnRelabel] at atIndex
    have va' := renameInto va j Θ all
    have vb' := renameInto vb j Θ all
    have sa' := renameInto sa j Θ all
    have sb' := renameInto sb j Θ all
    have direct' := renameInto direct j Θ all
    have back' := renameInto back j Θ all
    simp only [unaryRename,sucRelabel,zRelabel] at va' vb' sa' sb'
    simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at direct' back'
    have shiftA := exact_OpenInstalledShiftRawExchange P U (exact_LexicalInstanceHeaders F Decl TV HV)
      B β Θ d a' b' l r va' vb' sa' sb' direct' shiftL shiftR
    have shiftB := exact_OpenInstalledShiftRawExchange P U (exact_LexicalInstanceHeaders F Decl TV HV)
      B β Θ d b' a' r l vb' va' sb' sa' back' shiftR shiftL
    have first := (exact_OpenLexicalSingletonRuns H B β Θ a' d t k).2.2 l atIndex shiftL
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B β Θ a' d l sa' shiftL)
    have second := (exact_OpenLexicalSingletonRuns H B β Θ b' d t k).2.2 r atIndex shiftR
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B β Θ b' d r sb' shiftR)
    have m₁ := renameInto one j Θ all
    have m₂ := renameInto two j Θ all
    simp only [matrixColumnReportRename,boundTermRename] at m₁ m₂
    change D B Θ ((imageRelation R true x y).relabel j)
    rw [relationRename]
    exact finish H R a' b' d t k (x.relabel j) (y.relabel j) l r first second m₁ m₂
      (rawLaw B β Θ l r shiftA shiftB)
  · let above := ltF depth idx
    let Δ := above :: Γ
    have older : D B Δ above := ⟨.hypothesis List.mem_cons_self⟩
    apply orderCases Δ depth idx goal older
    intro β j Θ gap keep ⟨difference⟩
    let d := depth.relabel j
    let t := ty.relabel j
    let k := idx.relabel j
    let ix := OrdinaryArithmetic.addTerm d gap
    let raw := boundTerm t ix
    have all : ∀ p ∈ Γ, p.relabel j ∈ Θ := fun p hp => keep p (List.mem_cons_of_mem above hp)
    have later := renameInto older j Θ keep
    simp only [above,orderRename] at later
    have predecessor : D B Θ (eqn k (suc ix)) := ⟨trans (symm difference) (addSucc d gap)⟩
    have first := (exact_OpenLexicalSingletonRuns H B β Θ (a.relabel j) d t k).2.1 ix later predecessor
    have second := (exact_OpenLexicalSingletonRuns H B β Θ (b.relabel j) d t k).2.1 ix later predecessor
    have m₁ := renameInto one j Θ all
    have m₂ := renameInto two j Θ all
    simp only [matrixColumnReportRename,boundTermRename] at m₁ m₂
    change D B Θ ((imageRelation R true x y).relabel j)
    rw [relationRename]
    exact finish H R (a.relabel j) (b.relabel j) d t k (x.relabel j) (y.relabel j) raw raw
      first second m₁ m₂ (laws.equal true B β Θ raw raw ⟨refl raw⟩)

theorem exact_OpenLexicalHeterogeneousBound : OpenLexicalHeterogeneousBound := by
  intro F Decl TV HV P R laws rawLaw B α Γ a b Va H
    sa sb va vb direct back β j Δ depth ty idx x y keep one two
  have sa' := renameInto sa j Δ keep
  have sb' := renameInto sb j Δ keep
  have va' := renameInto va j Δ keep
  have vb' := renameInto vb j Δ keep
  have direct' := renameInto direct j Δ keep
  have back' := renameInto back j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at sa' sb' va' vb'
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at direct' back'
  exact boundPair F Decl TV HV P R laws rawLaw (a.relabel j) (b.relabel j) depth ty idx x y
    sa' sb' va' vb' direct' back' one two

#print axioms exact_OpenLexicalHeterogeneousBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeHeterogeneousBoundProofV1
