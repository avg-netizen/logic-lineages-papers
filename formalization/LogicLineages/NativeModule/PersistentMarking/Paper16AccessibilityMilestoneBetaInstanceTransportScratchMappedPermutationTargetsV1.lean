module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

def mappedPermutationReports {α : Type} (F : Program 3)
    (left right arg depth mappedLeft mappedRight : OTerm α) : Formula α :=
  graph2 permutation (suc z) left right ⊓
    (graph3 (scratchMap F) mappedLeft left arg depth ⊓
      graph3 (scratchMap F) mappedRight right arg depth)

def mappedPermutationClause {α : Type} (F : Program 3)
    (left right arg depth mappedLeft mappedRight : OTerm α) : Formula α :=
  (mappedPermutationReports F left right arg depth mappedLeft mappedRight).imp
    (graph2 permutation (suc z) mappedLeft mappedRight)

def mappedPermutationMatrix {α : Type} (F : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 5) :=
  let vars : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  mappedPermutationClause F (raw.relabel Sum.inl) (vars 0) (vars 1) (vars 2) (vars 3) (vars 4)

def mappedPermutationAtRaw {α : Type} (F : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (mappedPermutationMatrix F raw)

def mappedPermutationPredicate {α : Type} (F : Program 3) : Formula (α ⊕ Fin 1) :=
  mappedPermutationAtRaw F (.var (.inr 0))

def mappedPermutationBelowRaw {α : Type} (F : Program 3) (raw : OTerm α) : Formula α :=
  below (mappedPermutationPredicate F) raw

def ScratchMappedPermutationStep : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (mappedPermutationBelowRaw F raw) → D B Γ (mappedPermutationAtRaw F raw)

def ScratchMappedPermutationInduction : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (mappedPermutationAtRaw F raw)

/-- An arbitrary positive original bag permutation maps to an actual
positive original bag permutation, with both images obtained using the
identical Program F and passive arithmetic coordinates. -/
def ScratchMappedPermutation : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right arg depth mappedLeft mappedRight : OTerm α),
    D B Γ (mappedPermutationReports F left right arg depth mappedLeft mappedRight) →
    D B Γ (programGraph permutation (suc z) ![mappedLeft,mappedRight])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1
