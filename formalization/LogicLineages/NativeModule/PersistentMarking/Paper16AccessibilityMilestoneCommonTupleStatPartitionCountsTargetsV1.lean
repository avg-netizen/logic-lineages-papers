module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1

/-! Actual source/target physical partitions, original permutation and append counts. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalAdditionLawsProof (add)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenPartitionCountSum : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (source joined front tail n f t : OTerm α),
    D B Γ (programGraph permutation (suc z) ![source,joined]) → D B Γ (appendGraph joined front tail) →
    D B Γ (unary poolLength n source) → D B Γ (unary poolLength f front) →
    D B Γ (unary poolLength t tail) → D B Γ (eqn n (add f t))
def OpenPartitionCountBounds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (source target left right kept removed added ns nt nk nr na cap : OTerm α),
    D B Γ (programGraph permutation (suc z) ![source,left]) →
    D B Γ (programGraph permutation (suc z) ![target,right]) →
    D B Γ (appendGraph left kept removed) → D B Γ (appendGraph right kept added) →
    D B Γ (unary poolLength ns source) → D B Γ (unary poolLength nt target) →
    D B Γ (unary poolLength nk kept) → D B Γ (unary poolLength nr removed) →
    D B Γ (unary poolLength na added) → D B Γ (ltF ns (suc cap)) → D B Γ (ltF nt (suc cap)) →
    D B Γ (ltF nk (suc cap) ⊓ (ltF nr (suc cap) ⊓ ltF na (suc cap)))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsTargetsV1
