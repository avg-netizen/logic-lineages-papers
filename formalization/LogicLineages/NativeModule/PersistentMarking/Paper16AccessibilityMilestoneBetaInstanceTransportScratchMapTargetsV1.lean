module

public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalAcceptance (constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

/-- The physical ordered scratch list map applies the same callback
and passive insertion value/depth to every element in the original order. -/
def scratchMapHead (F : Program 3) : Program 4 :=
  .composition F ![.projection 2,.projection 3,.projection 0]

def scratchMapStep (F : Program 3) : Program 4 :=
  .composition consCode ![scratchMapHead F,.projection 1]

def scratchMap (F : Program 3) : Program 3 :=
  listRec (constantZero 2) (scratchMapStep F)

def OpenScratchMapNil : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (arg depth : OTerm α),
    D B Γ (programGraph (scratchMap F) z ![z,arg,depth])

def OpenScratchMapCons : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input arg depth head tail mappedHead mappedTail result : OTerm α),
    D B Γ (consGraph input head tail) →
    D B Γ (programGraph F mappedHead ![arg,depth,head]) →
    D B Γ (programGraph (scratchMap F) mappedTail ![tail,arg,depth]) →
    D B Γ (consGraph result mappedHead mappedTail) →
    D B Γ (programGraph (scratchMap F) result ![input,arg,depth])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1
