module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)

def shiftSource : Program 2 := callOne cellHead (.projection 1)
def shiftDest : Program 2 := callOne cellTail (.projection 1)
def shiftDestTail : Program 2 := .composition dropContext ![.projection 0,shiftDest]
def shiftTailCheck : Program 2 := .composition equalityTest ![shiftDestTail,shiftSource]
def shiftTail : Program 2 := conjunction (callOne cellGood (.projection 1)) shiftTailCheck
def shiftContext : Program 4 := prefixContext shiftTail

def OpenLexicalShiftTail : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (amount src dst : OTerm α),
    D B Γ (programGraph shiftTail (suc z) ![amount,rawCons src dst]) ↔
    D B Γ (programGraph dropContext src ![amount,dst])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2
