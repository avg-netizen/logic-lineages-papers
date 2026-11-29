module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1

/-! Read both physical measure columns together and retape their literal
reports through proved equality of source keys or outputs. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover)
open ID1Completion.InternalControlGraphSupportProof (outputTransport projectionValue valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def queries (M : Program 1) : Fin 2 → Program 2 := fun i =>
  .composition M (fun _ : Fin 1 => .projection i)

theorem exact_PhysicalMeasurePair (F : Program 1) (terms : Bool) (a b : OTerm α) (goal : Formula α)
    (given : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (l r : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary (physicalMeasure F terms) l (a.relabel j)) →
      D B Δ (unary (physicalMeasure F terms) r (b.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let M := physicalMeasure F terms
  apply queryCases (queries M) ![a,b] goal
  intro β j ys Δ keep physical
  let x := a.relabel j
  let y := b.relabel j
  let tape : Fin 2 → OTerm β := ![x,y]
  simp only [binaryInputsRename] at physical
  have l := unaryRecover M (.projection 0) (ys 0) x tape (physical 0) (projectionValue 0 tape)
  have r := unaryRecover M (.projection 1) (ys 1) y tape (physical 1) (projectionValue 1 tape)
  exact given β j Δ (ys 0) (ys 1) keep l r

theorem exact_EqualPhysicalMeasure (F : Program 1) (terms : Bool) (a b l r : OTerm α)
    (same : D B Γ (eqn a b))
    (left : D B Γ (unary (physicalMeasure F terms) l a))
    (right : D B Γ (unary (physicalMeasure F terms) r b)) : D B Γ (eqn l r) :=
  valueUnique (physicalMeasure F terms) l r ![b]
    (exchangeImageUnaryTape (physicalMeasure F terms) a b l same left) right

theorem exact_AlignPhysicalMeasure (F : Program 1) (terms : Bool) (b l r : OTerm α)
    (same : D B Γ (eqn l r))
    (right : D B Γ (unary (physicalMeasure F terms) r b)) :
    D B Γ (unary (physicalMeasure F terms) l b) :=
  outputTransport (physicalMeasure F terms) r l ![b] (same.map symm) right

#print axioms exact_PhysicalMeasurePair
#print axioms exact_EqualPhysicalMeasure
#print axioms exact_AlignPhysicalMeasure

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
