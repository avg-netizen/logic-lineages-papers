module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowRowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (zeroSuccessorCases programRename successorValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralSyntaxMemoWindowRowProof (exact_OpenContextWindowRow)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRawTransport zeroWindow windowRename)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxUpdate strictAuxPositive strictAuxWindow)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1 (exact_OpenCoherentBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem literalBase (base : Program 2) (T : Program 1) (ctx ty prior : OTerm α)
    (nonaux : D B Γ (unary termShape z (suc prior)))
    (window : D B Γ (windowAt (strictAuxWindow base T) ctx ty (suc prior))) :
    D B Γ (programGraph base (suc ty) ![ctx,suc prior]) := by
  apply exact_OpenContextWindowRow (strictAuxUpdate base T) ctx prior ty _ window
  intro β j Δ old keep _ row
  let q := prior.relabel j
  let c := ctx.relabel j
  let t := ty.relabel j
  let xs : Fin 4 → OTerm β := ![q,old,c,z]
  have observedShape := renameInto nonaux j Δ keep
  simp only [unaryRename,zRelabel,sucRelabel] at observedShape
  have key : D B Δ (programGraph currentKey (suc q) xs) :=
    unaryGraph .succ (.projection 0) (suc q) q xs (successorValue ![q]) (projectionValue 0 xs)
  have noAux : D B Δ (programGraph shapeCheck z xs) :=
    unaryGraph termShape currentKey z (suc q) xs observedShape key
  have observed := zeroBranchElim shapeCheck (binaryAfter base (.projection 2) currentKey)
    (strictAuxPositive T) (suc t) xs noAux row
  simp only [programRename,binaryInputsRename,sucRelabel]
  apply compositionRecover base ![.projection 2,currentKey] (suc t) xs ![c,suc q] observed
  intro i
  exact Fin.cases (projectionValue 2 xs) (Fin.cases key (fun k => Fin.elim0 k)) i

private theorem moveBase (base : Program 2) (ctx ty a b : OTerm α)
    (same : D B Γ (eqn a b)) (held : D B Γ (programGraph base (suc ty) ![ctx,a])) :
    D B Γ (programGraph base (suc ty) ![ctx,b]) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 2 Γ (OrdinaryArithmetic.graphFormula base) (suc ty) ![ctx,a] ![ctx,b] _ held
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl ctx⟩ (Fin.cases same (fun k => Fin.elim0 k)) i

theorem exact_OpenStrictNonAuxBase : OpenStrictNonAuxBase := by
  intro C s base T B α Γ ctx ty raw shape held
  let W := strictAuxWindow base T
  have seen := ((exact_OpenSealedWindow C s W ctx ty raw).1 held).1
  let goal := programGraph base (suc ty) ![ctx,raw]
  apply zeroSuccessorCases Γ raw goal
  · let eq := eqn raw z
    have bad := windowRawTransport W ctx ty raw z
      ⟨Derivation.hypothesis List.mem_cons_self⟩ (addOne eq seen)
    exact (zeroWindow (strictAuxUpdate base T) ctx ty bad).map Derivation.explosion
  · intro β j Δ q keep same
    have w := renameInto seen j Δ keep
    have a := renameInto shape j Δ keep
    change D B Δ ((NumberedWindowInternalAuxWindowOpenTargets.windowGraph W ctx ty raw).relabel j) at w
    rw [windowRename] at w
    simp only [unaryRename,zRelabel] at a
    let x := raw.relabel j
    let c := ctx.relabel j
    let t := ty.relabel j
    have strict := windowRawTransport W c t x (suc q) same w
    have report := moveUnary termShape z x (suc q) same a
    have call := literalBase base T c t q report strict
    simp only [goal,programRename,binaryInputsRename,sucRelabel]
    exact moveBase base c t (suc q) x (same.map symm) call

theorem exact_OpenLexicalMeasuredNonAuxParent : OpenLexicalMeasuredNonAuxParent := by
  intro s F Decl DA R TV HV fallback B α Γ ctx ty raw P V C T base shape held
  have row := exact_OpenStrictNonAuxBase C s base T B α Γ ctx ty raw shape held
  exact ((exact_OpenCoherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase P)
    B α Γ ctx raw ty).mp row).2

#print axioms exact_OpenStrictNonAuxBase
#print axioms exact_OpenLexicalMeasuredNonAuxParent
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalParentProofV1
