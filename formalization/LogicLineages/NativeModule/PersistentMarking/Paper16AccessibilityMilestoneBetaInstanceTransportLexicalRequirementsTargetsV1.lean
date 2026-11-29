module

public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalApplicationCertificateConstructors (leftOf rightOf graph2)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)

/-- Requirements use the original scratch-list codec, with native
pairing for each [index, type]. The context remains original sparse. -/
def requirementSlot : Program 3 :=
  .composition slotCheck ![leftOf (.projection 0),.projection 2,rightOf (.projection 0)]

def requirementStep : Program 3 := conjunction requirementSlot (.projection 1)

def requirementCheck : Program 2 := listRec (constantOne 1) requirementStep

def requirementsHold {α : Type} (code ctx : OTerm α) : Formula α :=
  graph2 requirementCheck (suc z) code ctx

def requirementEntry {α : Type} (entry index ty : OTerm α) : Formula α :=
  graph2 pairing entry index ty

def LexicalRequirementsNil : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx : OTerm α),
    D B Γ (requirementsHold z ctx)

def LexicalRequirementsCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entry code tail index ty ctx : OTerm α),
    D B Γ (consGraph code entry tail) →
    D B Γ (requirementEntry entry index ty) →
    (D B Γ (requirementsHold code ctx) ↔
      D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty] ⊓ requirementsHold tail ctx))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
