module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxMemoTransportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedAuxPairDecreaseProof

/-! Map a physical auxiliary exchange through the actual substitution matrix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryImageEdgeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralMemoRoundApplicationMotiveProof (varyAuxiliary)
open NumberedWindowInternalLiteralMemoVaryingParentProof (varyingOperandType)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def MatrixVaryingApplicationCases : Prop :=
  ∀ (bound : Program 3) (v : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth dom cod varying fixed out : OTerm α) (goal : Formula α),
    let M := singletonMatrixValue bound
    G B Γ M (suc out) ![input,depth,varyAuxiliary v dom cod varying fixed] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ M (suc a) ![input.relabel j,depth.relabel j,varying.relabel j] →
      G B Δ M (suc b) ![input.relabel j,depth.relabel j,fixed.relabel j] →
      Nonempty (Derivation B Δ (eqn (out.relabel j)
        (varyAuxiliary v (dom.relabel j) (cod.relabel j) a b))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def AuxiliaryImageEdgeStep : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1) (bound : Program 3)
    (v : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst dom cod q r fixed left right : OTerm α),
    let M := singletonMatrixValue bound
    let Tg := selectedBiAuxType s T TV
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    let Base := joinedBiAuxBase s X base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let a := varyAuxiliary v dom cod q fixed
    let b := varyAuxiliary v dom cod r fixed
    CanReverse Base →
    G B Γ M (suc left) ![input,depth,a] →
    G B Γ M (suc right) ![input,depth,b] →
    Nonempty (Derivation B Γ (acceptEdge E src (varyingOperandType v dom cod) q r)) →
    Nonempty (Derivation B Γ (windowAt Q dst cod left)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (l h : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (ltF (pairTerm (q.relabel j) (r.relabel j))
        (pairTerm (varyAuxiliary v (dom.relabel j) (cod.relabel j) (q.relabel j) (fixed.relabel j))
          (varyAuxiliary v (dom.relabel j) (cod.relabel j) (r.relabel j) (fixed.relabel j))))) →
      G B Δ M (suc l) ![input.relabel j,depth.relabel j,q.relabel j] →
      G B Δ M (suc h) ![input.relabel j,depth.relabel j,r.relabel j] →
      Nonempty (Derivation B Δ (acceptEdge E (src.relabel j)
        (varyingOperandType v (dom.relabel j) (cod.relabel j)) (q.relabel j) (r.relabel j))) →
      Nonempty (Derivation B Δ (eqn l h ⊔
        acceptEdge E (dst.relabel j) (varyingOperandType v (dom.relabel j) (cod.relabel j)) l h))) →
    Nonempty (Derivation B Γ (eqn left right ⊔ acceptEdge E dst cod left right))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryImageEdgeTargetsV1
