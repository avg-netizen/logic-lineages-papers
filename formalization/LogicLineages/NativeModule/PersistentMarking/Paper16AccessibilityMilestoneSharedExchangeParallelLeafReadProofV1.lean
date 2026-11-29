module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Frozen target SHA-256 `2b258fb535654b02c2280e751a38426cb774125248204d08dd4aa687898a8190`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (projectionValue valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneSharedExchangeParallelLeafProofV1 (exact_OpenParallelLeaf)
open Paper16AccessibilityMilestoneSharedExchangeParallelReadTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelLeaf reverseRaw)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weak {φ : Formula α} (h : D B Γ φ) (p : Formula α) : D B (p :: Γ) φ :=
  h.map (fun d => addHyp d p)

private theorem openReverse (X : Program 2) (a b : OTerm α)
    (h : G B Γ (reverseRaw X) (suc z) ![a,b]) :
    G B Γ X (suc z) ![b,a] :=
  compositionRecover X ![.projection 1,.projection 0] (suc z) ![a,b] ![b,a] h
    (fun j => Fin.cases (projectionValue 1 ![a,b])
      (Fin.cases (projectionValue 0 ![a,b]) (fun k => Fin.elim0 k)) j)

theorem exact_OpenParallelLeafView : OpenParallelLeafView := by
  intro X flag B α Γ a b
  let tape : Fin 2 → OTerm α := ![a,b]
  let same := eqn a b
  let rest : Formula α := if flag then programGraph X (suc z) ![a,b] ⊓ programGraph X (suc z) ![b,a] else ⊥
  let leaf := parallelLeaf X flag
  constructor
  · intro held
    change D B Γ (same.not.imp rest)
    apply Nonempty.map Derivation.implicationIntroduction
    let Δ := same.not :: Γ
    have zero := equalityReject (body := B) (Gamma := Δ) a b ⟨.hypothesis List.mem_cons_self⟩
    have active := weak held same.not
    cases flag
    · have wrong := zeroBranchElim equalityTest (constantZero 2) (constantOne 2) (suc z) tape zero active
      obtain ⟨e⟩ := valueUnique (constantZero 2) (suc z) z tape wrong (constantZeroValue tape)
      exact ⟨sucNeZeroApply e⟩
    · have both := zeroBranchElim equalityTest (conjunction X (reverseRaw X)) (constantOne 2)
        (suc z) tape zero active
      obtain ⟨paid⟩ := conjunctionRecover X (reverseRaw X) tape both
      obtain ⟨reverse⟩ := openReverse X a b ⟨.conjunctionRight paid⟩
      exact ⟨.conjunctionIntroduction (.conjunctionLeft paid) reverse⟩
  · intro cases
    have first : G B (same :: Γ) leaf (suc z) tape :=
      (exact_OpenParallelLeaf X flag B α (same :: Γ) a b).1 ⟨.hypothesis List.mem_cons_self⟩
    have second : G B (rest :: Γ) leaf (suc z) tape := by
      have held : Derivation B (rest :: Γ) rest := .hypothesis List.mem_cons_self
      cases flag
      · exact ⟨.explosion held⟩
      · exact (exact_OpenParallelLeaf X true B α (rest :: Γ) a b).2.1 rfl
          ⟨.conjunctionLeft held⟩ ⟨.conjunctionRight held⟩
    obtain ⟨read⟩ := cases
    obtain ⟨a₁⟩ := first
    obtain ⟨b₁⟩ := second
    exact ⟨disjunctionElimination read (.implicationIntroduction a₁) (.implicationIntroduction b₁)⟩

#print axioms exact_OpenParallelLeafView

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelLeafReadProofV1
