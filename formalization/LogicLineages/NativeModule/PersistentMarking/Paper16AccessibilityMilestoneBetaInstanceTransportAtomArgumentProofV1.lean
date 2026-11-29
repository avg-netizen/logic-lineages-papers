module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicShapeDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (alignSource)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest)
open NumberedWindowInternalLiteralAtomicLeastShapeProof
  (freeAtom bottomAtom queryAtOutput exact_OpenLiteralAtomicGuardedLeastSingleton)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAuxProfileLeastProof (auxProfileLeast)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atomicAtReport (u ctx dom arg c ty raw : OTerm α)
    (address : D B Γ (addressReport u ctx dom arg))
    (built : D B Γ (eqn u (addressTerm c ty raw)))
    (atomic : D B Γ (unary atomicTest (suc z) raw)) :
    D B Γ (unary atomicTest (suc z) arg) := by
  obtain ⟨_,_,same⟩ := alignSource u c ty raw ctx dom arg built address
  exact headTransport atomicTest (suc z) raw arg Fin.elim0 (same.map symm) atomic

theorem exact_AtomicBetaArgumentClass : AtomicBetaArgumentClass := by
  intro L₀ B α Γ u ctx dom arg a address atomArg least
  have rawAtom : D B Γ (unary atomicTest (suc z) arg) := by
    rcases atomArg with free | bottom
    · apply exact_OpenLiteralAtomicShapeDecode 0 1 u (unary atomicTest (suc z) arg) free
      intro β j Δ c ty fields keep size equation
      rcases fields with _ | ⟨n,_ | ⟨d,ds⟩⟩ <;> simp at size
      simp only [unaryRename,sucRelabel,zRelabel]
      have pulled := renameInto address j Δ keep
      rw [addressReportRename] at pulled
      exact atomicAtReport (u.relabel j) (ctx.relabel j) (dom.relabel j) (arg.relabel j)
        c ty (freeTerm ty n) pulled equation (freeAtom ty n)
    · apply exact_OpenLiteralAtomicShapeDecode 3 0 u (unary atomicTest (suc z) arg) bottom
      intro β j Δ c ty fields keep size equation
      rcases fields with _ | ⟨n,ds⟩ <;> simp at size
      simp only [unaryRename,sucRelabel,zRelabel]
      have pulled := renameInto address j Δ keep
      rw [addressReportRename] at pulled
      exact atomicAtReport (u.relabel j) (ctx.relabel j) (dom.relabel j) (arg.relabel j)
        c ty (bottomTerm ty) pulled equation (bottomAtom ty)
  exact exact_OpenLiteralAtomicGuardedLeastSingleton (headerLeast (auxProfileLeast L₀)) ctx dom a arg
    least (queryAtOutput a arg rawAtom)

#print axioms exact_AtomicBetaArgumentClass

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomArgumentProofV1
