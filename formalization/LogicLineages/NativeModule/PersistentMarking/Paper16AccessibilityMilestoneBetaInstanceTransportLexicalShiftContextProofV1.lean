module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1 (OpenLexicalExposedTailSlots)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1 (exact_OpenLexicalSlotOffset)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem pairRead (p : Program 1) (amount state out : OTerm α)
    (observed : D B Γ (programGraph p out ![state])) :
    D B Γ (programGraph (callOne p (.projection 1)) out ![amount,state]) := by
  apply compositionValue p (fun _ : Fin 1 => .projection 1) out ![amount,state] ![state] observed
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![amount,state]

private theorem dropRead (amount src dst observed : OTerm α)
    (tail : D B Γ (programGraph cellTail dst ![rawCons src dst]))
    (run : D B Γ (programGraph dropContext observed ![amount,dst])) :
    D B Γ (programGraph shiftDestTail observed ![amount,rawCons src dst]) := by
  let tape : Fin 2 → OTerm α := ![amount,rawCons src dst]
  apply compositionValue dropContext ![.projection 0,shiftDest] observed tape ![amount,dst] run
  intro i
  exact Fin.cases (projectionValue 0 tape)
    (Fin.cases (pairRead cellTail amount (rawCons src dst) dst tail) (fun j => Fin.elim0 j)) i

theorem exact_OpenLexicalShiftTail : OpenLexicalShiftTail := by
  intro B α Γ amount src dst
  let state := rawCons src dst
  let tape : Fin 2 → OTerm α := ![amount,state]
  let goal := programGraph dropContext src ![amount,dst]
  constructor
  · intro accepted
    apply programCases dropContext ![amount,dst] goal
    intro β j Δ observed keep value
    rw [binaryInputsRename] at value
    let a := amount.relabel j
    let s := src.relabel j
    let t := dst.relabel j
    let entry := rawCons s t
    let xs : Fin 2 → OTerm β := ![a,entry]
    have moved := renameInto accepted j Δ keep
    simp only [programRename,binaryInputsRename,rawConsRename,sucRelabel,zRelabel] at moved
    obtain ⟨node⟩ := canonicalCell (body := B) (Γ := Δ) s t
    obtain ⟨held⟩ := conjunctionRecover (callOne cellGood (.projection 1)) shiftTailCheck xs moved
    have atSource := pairRead cellHead a entry s
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight node)⟩
    have atDest := dropRead a s t observed ⟨Derivation.conjunctionRight (Derivation.conjunctionRight node)⟩ value
    have test : D B Δ (programGraph equalityTest (suc z) ![observed,s]) := by
      apply compositionRecover equalityTest ![shiftDestTail,shiftSource] (suc z) xs ![observed,s]
        ⟨Derivation.conjunctionRight held⟩
      intro i
      exact Fin.cases atDest (Fin.cases atSource (fun k => Fin.elim0 k)) i
    simp only [goal,programRename,binaryInputsRename]
    exact outputTransport dropContext observed s ![a,t] (equalityOfAcceptance observed s test) value
  · intro good
    obtain ⟨node⟩ := canonicalCell (body := B) (Γ := Γ) src dst
    have recognized := pairRead cellGood amount state (suc z) ⟨Derivation.conjunctionLeft node⟩
    have atSource := pairRead cellHead amount state src
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight node)⟩
    have atDest := dropRead amount src dst src ⟨Derivation.conjunctionRight (Derivation.conjunctionRight node)⟩ good
    apply conjunctionAccept (callOne cellGood (.projection 1)) shiftTailCheck tape recognized
    apply compositionValue equalityTest ![shiftDestTail,shiftSource] (suc z) tape ![src,src] (equalitySelf src)
    intro i
    exact Fin.cases atDest (Fin.cases atSource (fun k => Fin.elim0 k)) i

theorem exact_OpenLexicalExposedShiftTail : OpenLexicalExposedTailSlots shiftTail := by
  intro B α Γ amount src dst index ty actual held
  exact exact_OpenLexicalSlotOffset B α Γ index amount src dst ty
    ((exact_OpenLexicalShiftTail B α Γ amount src dst).mp actual) held

#print axioms exact_OpenLexicalShiftTail
#print axioms exact_OpenLexicalExposedShiftTail

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextProofV1
