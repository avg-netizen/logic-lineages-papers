module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameRawTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

/-! The physical function context remains on the same depth and typed
matrix context. Both parent images use the very same mapped operand. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm functionWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenFunctionFrameMatrixImages : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (M : Program 3) (C : Program 4),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (input depth src dst ty parsed q r left right dom cod fn dest operand : OTerm α) (goal : Formula α),
      D B Γ (matrixContextAt C input depth src dst) →
      D B Γ (parserGraph (suc parsed) dst) →
      D B Γ (eqn q (auxiliaryTerm dom cod fn operand)) →
      D B Γ (eqn r (auxiliaryTerm dom cod dest operand)) →
      D B Γ (matrixColumnReport true M input depth q left) →
      D B Γ (matrixColumnReport true M input depth r right) →
      D B Γ (windowAt Q dst ty left) → D B Γ (windowAt Q dst ty right) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b fixed : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (matrixContextAt C (input.relabel j) (depth.relabel j) (src.relabel j) (dst.relabel j)) →
        D B Δ (parserGraph (suc (parsed.relabel j)) (dst.relabel j)) →
        D B Δ (matrixColumnReport true M (input.relabel j) (depth.relabel j) (fn.relabel j) a) →
        D B Δ (matrixColumnReport true M (input.relabel j) (depth.relabel j) (dest.relabel j) b) →
        D B Δ (matrixColumnReport true M (input.relabel j) (depth.relabel j) (operand.relabel j) fixed) →
        D B Δ (eqn (left.relabel j) (auxiliaryTerm (dom.relabel j) (cod.relabel j) a fixed)) →
        D B Δ (eqn (right.relabel j) (auxiliaryTerm (dom.relabel j) (cod.relabel j) b fixed)) →
        D B Δ (windowAt Q (dst.relabel j) (rawCons (dom.relabel j) (cod.relabel j)) a) →
        D B Δ (windowAt Q (dst.relabel j) (rawCons (dom.relabel j) (cod.relabel j)) b) →
        D B Δ (windowAt Q (dst.relabel j) (dom.relabel j) fixed) →
        D B Δ (goal.relabel j)) →
      D B Γ goal

def FunctionFrameImagesEqual : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod a b fixed left right : OTerm α),
    D B Γ (eqn left (auxiliaryTerm dom cod a fixed)) →
    D B Γ (eqn right (auxiliaryTerm dom cod b fixed)) →
    D B Γ (eqn a b) → D B Γ (eqn left right)

def FunctionFrameImageRaw : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (leaf : Nat → Program 3) (other : Program 3),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let old := selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other)
    let Va := unitAuxSyntax V TV
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (dst ty dom cod a cert b fixed left right : OTerm α),
      D B Γ (eqn ty cod) →
      D B Γ (eqn left (auxiliaryTerm dom cod a fixed)) →
      D B Γ (eqn right (auxiliaryTerm dom cod b fixed)) →
      D B Γ (windowAt Q dst ty left) → D B Γ (windowAt Q dst ty right) →
      D B Γ (unary Va (suc z) left) → D B Γ (unary Va (suc z) right) →
      D B Γ (programGraph old (suc z) ![dst,rawCons dom cod,a,cert,b]) →
      D B Γ (programGraph old (suc z) ![dst,ty,left,functionWitnessTerm cert,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixTargetsV1
