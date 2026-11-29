module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Frozen target SHA-256 `b3d20c34bcae51ed381a4cab2804b06093c12de24b36ec931ea05ecd04b2e993`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageSyntax imageExchange)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem projectionRead {n : Nat} (p : Program 1) (i : Fin n) (xs : Fin n → OTerm α) (out : OTerm α) :
    G B Γ (annotationSide p i) out xs ↔ G B Γ p out ![xs i] := by
  let read (j : Fin 1) : G B Γ (.projection i) ((![xs i] : Fin 1 → OTerm α) j) xs := by
    obtain rfl := Fin.eq_zero j
    exact projectionValue i xs
  exact ⟨fun h => compositionRecover p (fun _ : Fin 1 => .projection i) out xs ![xs i] h read,
    fun h => compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] h read⟩

theorem exact_OpenParallelAnnotationComparison : OpenParallelAnnotationComparison := by
  intro Ann B α Γ a b t u left right
  let xs : Fin 2 → OTerm α := ![a,b]
  let fs : Fin 2 → Program 2 := ![annotationSide Ann 0,annotationSide Ann 1]
  have reads (j : Fin 2) : G B Γ (fs j) ((![t,u] : Fin 2 → OTerm α) j) xs :=
    Fin.cases ((projectionRead Ann 0 xs t).mpr left)
      (Fin.cases ((projectionRead Ann 1 xs u).mpr right) (fun k => Fin.elim0 k)) j
  exact ⟨fun h => equalityOfAcceptance t u (compositionRecover equalityTest fs (suc z) xs ![t,u] h reads),
    fun h => compositionValue equalityTest fs (suc z) xs ![t,u] (equalityOfEqual t u h) reads⟩

theorem exact_OpenGuardedParallelTerm : OpenGuardedParallelTerm := by
  intro P B α Γ ctx ty a b
  let V := imageSyntax P true
  let l := annotationSide V (2 : Fin 4)
  let r := annotationSide V (3 : Fin 4)
  let relation := parallelRelation (imageExchange P true) true
  let parts : Fin 2 → Program 4 := ![.projection 2,.projection 3]
  let rel := Program.composition relation parts
  let xs : Fin 4 → OTerm α := ![ctx,ty,a,b]
  have reads (i : Fin 2) : G B Γ (parts i) ((![a,b] : Fin 2 → OTerm α) i) xs :=
    Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs) (fun k => Fin.elim0 k)) i
  change G B Γ (conjunction l (conjunction r rel)) (suc z) xs ↔ _
  constructor
  · intro held
    obtain ⟨one⟩ := conjunctionRecover l (conjunction r rel) xs held
    obtain ⟨two⟩ := conjunctionRecover r rel xs ⟨.conjunctionRight one⟩
    exact ⟨(projectionRead V 2 xs (suc z)).mp ⟨.conjunctionLeft one⟩,
      (projectionRead V 3 xs (suc z)).mp ⟨.conjunctionLeft two⟩,
      compositionRecover relation parts (suc z) xs ![a,b] ⟨.conjunctionRight two⟩ reads⟩
  · rintro ⟨first,second,edge⟩
    exact conjunctionAccept l _ xs ((projectionRead V 2 xs (suc z)).mpr first)
      (conjunctionAccept r rel xs ((projectionRead V 3 xs (suc z)).mpr second)
        (compositionValue relation parts (suc z) xs ![a,b] edge reads))

#print axioms exact_OpenParallelAnnotationComparison
#print axioms exact_OpenGuardedParallelTerm

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelAnnotationTapeProofV1
