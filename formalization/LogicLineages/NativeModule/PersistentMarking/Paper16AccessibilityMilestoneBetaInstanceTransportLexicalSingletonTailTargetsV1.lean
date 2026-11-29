module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalIntrinsicBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2 (shiftSource shiftDest)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1 (matchedDropContext)

def singletonCandidate (P : LexicalPrograms) : Program 2 :=
  .composition (lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements)
    ![shiftDest,.projection 0]

def singletonExpectedContext (P : LexicalPrograms) : Program 2 :=
  consOf (callOne predecessor (singletonCandidate P)) shiftDest

def singletonTailCheck (P : LexicalPrograms) : Program 2 :=
  branch (singletonCandidate P) (constantZero 2)
    (.composition equalityTest ![shiftSource,singletonExpectedContext P])

def singletonTail (P : LexicalPrograms) : Program 2 :=
  conjunction (callOne cellGood (.projection 1)) (singletonTailCheck P)

def singletonContext (P : LexicalPrograms) : Program 4 := matchedDropContext (singletonTail P)

def OpenLexicalSingletonTailIntro : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst arg dom : OTerm α),
    D B Γ (lexicalReport P dst arg dom) →
    D B Γ (programGraph (singletonTail P) (suc z) ![arg,rawCons (rawCons dom dst) dst])

def OpenLexicalSingletonTailCases : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst arg : OTerm α) (goal : Formula α),
    D B Γ (programGraph (singletonTail P) (suc z) ![arg,rawCons src dst]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (src.relabel j) (rawCons dom (dst.relabel j))) →
      D B Δ (lexicalReport P (dst.relabel j) (arg.relabel j) dom) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1
