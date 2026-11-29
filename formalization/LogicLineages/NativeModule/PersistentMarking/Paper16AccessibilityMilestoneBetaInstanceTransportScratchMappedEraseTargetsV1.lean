module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountAllQueriesTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)

def mappedEraseReports {α : Type} (F : Program 3)
    (raw arg depth needle code rest mappedRaw mappedNeedle mappedRest rebuilt : OTerm α) :
    Formula α :=
  scratchEraseHit raw needle code rest ⊓
    (graph3 (scratchMap F) mappedRaw raw arg depth ⊓
      (graph3 F mappedNeedle arg depth needle ⊓
        (graph3 (scratchMap F) mappedRest rest arg depth ⊓
          consGraph rebuilt mappedNeedle mappedRest)))

def mappedEraseClause {α : Type} (F : Program 3)
    (raw arg depth needle code rest mappedRaw mappedNeedle mappedRest rebuilt : OTerm α) :
    Formula α :=
  (mappedEraseReports F raw arg depth needle code rest mappedRaw mappedNeedle mappedRest rebuilt).imp
    (graph2 permutation (suc z) mappedRaw rebuilt)

def mappedEraseMatrix {α : Type} (F : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 9) :=
  let vars : Fin 9 → OTerm (α ⊕ Fin 9) := fun i => .var (.inr i)
  mappedEraseClause F (raw.relabel Sum.inl) (vars 0) (vars 1) (vars 2)
    (vars 3) (vars 4) (vars 5) (vars 6) (vars 7) (vars 8)

/-- The exact multiplicity statement for the selected original erasure
image, for every callback and all arithmetic coordinates. -/
def mappedEraseAtRaw {α : Type} (F : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (mappedEraseMatrix F raw)

def mappedErasePredicate {α : Type} (F : Program 3) : Formula (α ⊕ Fin 1) :=
  mappedEraseAtRaw F (.var (.inr 0))

def mappedEraseBelowRaw {α : Type} (F : Program 3) (raw : OTerm α) : Formula α :=
  below (mappedErasePredicate F) raw

def ScratchMappedEraseStep : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (mappedEraseBelowRaw F raw) → D B Γ (mappedEraseAtRaw F raw)

def ScratchMappedErase : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (mappedEraseAtRaw F raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
