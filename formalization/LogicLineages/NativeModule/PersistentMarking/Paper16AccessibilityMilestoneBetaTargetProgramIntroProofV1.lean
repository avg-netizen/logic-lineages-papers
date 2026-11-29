module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreCallProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue outputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseApplicationOutputCore (selectedLeast selectedClass outputAddress)
open NumberedWindowInternalSparseApplicationOutputCoreCallProof (selectGraph)
open NumberedWindowInternalSparseApplicationOutputCoreEmitterProof (objectTape)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawDomain rawCodomain rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalSparseAddressPositiveOpenTapeProof (slotIntro)
open NumberedWindowGuardedGraphTargets (atSlot)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
open Paper16AccessibilityMilestoneBetaTargetProgramIntroTargetsV1

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem applicationAddressFromAccepted {B : Positive (Fin 1)} {α : Type}
    {Γ : List (Formula α)} (i : Program 1) (L : Program 3) (x u w t : OTerm α)
    (held : Nonempty (Derivation B Γ (accepts (applicationGuard i L) x u t))) :
    Nonempty (Derivation B Γ (programGraph (applicationAddress L) t ![x,u,w])) := by
  rw [exact_OriginalApplicationAcceptedGraph] at held
  apply exact_OpenLiteralApplicationRows i L x u t
    (programGraph (applicationAddress L) t ![x,u,w]) held
  intro β j Δ ctx result dom cod fn arg k _ _ _ parsed least emitted
  simp only [programRename,tripleInputsRename]
  let xs : Fin 3 → OTerm β := ![x.relabel j,u.relabel j,w.relabel j]
  let v := objectTape ctx dom cod fn arg (w.relabel j)
  obtain ⟨input⟩ := parsed
  let fields := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight input))
  let f := Derivation.conjunctionLeft fields
  let uRow := Derivation.conjunctionLeft (Derivation.conjunctionRight fields)
  let fnType := Derivation.conjunctionLeft (Derivation.conjunctionRight
    (Derivation.conjunctionRight fields))
  have ctxAt : Nonempty (Derivation B Δ (programGraph (atSlot rawContext 0) ctx xs)) :=
    slotIntro rawContext 0 ctx xs ⟨Derivation.conjunctionLeft f⟩
  have domAt : Nonempty (Derivation B Δ (programGraph (atSlot rawDomain 0) dom xs)) :=
    slotIntro rawDomain 0 dom xs ⟨Derivation.conjunctionLeft fnType⟩
  have codAt : Nonempty (Derivation B Δ (programGraph (atSlot rawCodomain 0) cod xs)) :=
    slotIntro rawCodomain 0 cod xs ⟨Derivation.conjunctionRight fnType⟩
  have fnAt : Nonempty (Derivation B Δ (programGraph (atSlot rawLeast 0) fn xs)) :=
    slotIntro rawLeast 0 fn xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight f)⟩
  have argAt : Nonempty (Derivation B Δ (programGraph (atSlot rawLeast 1) arg xs)) :=
    slotIntro rawLeast 1 arg xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight uRow)⟩
  have selected := selectGraph L (suc k) ctx dom cod fn arg (w.relabel j) least
  have cls : Nonempty (Derivation B Δ (programGraph (selectedClass L) k v)) := by
    apply compositionValue predecessor (fun _ : Fin 1 => selectedLeast L) k v ![suc k]
      (predecessorSuccessor k)
    intro a
    obtain rfl := Fin.eq_zero a
    exact selected
  let address := addressTerm ctx cod k
  have output : Nonempty (Derivation B Δ (programGraph (outputAddress L) address v)) := by
    apply compositionValue addressEmitter ![.projection 0,.projection 2,selectedClass L]
      address v ![ctx,cod,k] (addressGraph ctx cod k)
    intro a
    exact Fin.cases (projectionValue 0 v)
      (Fin.cases (projectionValue 2 v) (Fin.cases cls (fun e => Fin.elim0 e))) a
  have proposed : Nonempty (Derivation B Δ
      (programGraph (applicationAddress L) address xs)) := by
    apply compositionValue (outputAddress L) applicationTape address xs v output
    intro a
    exact Fin.cases ctxAt (Fin.cases domAt (Fin.cases codAt (Fin.cases fnAt
      (Fin.cases argAt (Fin.cases (projectionValue 2 xs) (fun e => Fin.elim0 e)))))) a
  obtain ⟨e⟩ := emitted
  exact outputTransport (applicationAddress L) address (t.relabel j) xs ⟨symm e⟩ proposed

theorem exact_BetaTargetIntro (A : InstalledWindow S K W) (U : Program 2) (c : Nat) :
    BetaTargetIntro A U c := by
  intro α Γ x u w t hd app cert hop
  let B := ID1Completion.SourcePresentation.sourceBody A.presentation c
  let p := windowApp A
  let h := windowHop A
  let L := A.least
  let xs : Fin 3 → OTerm α := ![x,u,w]
  have selected := applicationAddressFromAccepted A.scalar L x u w t app
  have appGraph : Nonempty (Derivation B Γ (programGraph p (suc z) ![x,u,t])) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  have checkedApp : Nonempty (Derivation B Γ (programGraph (applicationCheck p L) (suc z) xs)) := by
    apply compositionValue p ![.projection 0,.projection 1,applicationAddress L]
      (suc z) xs ![x,u,t] appGraph
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs)
      (Fin.cases selected (fun q => Fin.elim0 q))) i
  have checkedHop : Nonempty (Derivation B Γ (programGraph (hopCheck h L U) (suc z) xs)) := by
    apply compositionValue h ![applicationAddress L,betaCertificate U,.projection 2]
      (suc z) xs ![t,hd,w] hop
    intro i
    exact Fin.cases selected (Fin.cases cert (Fin.cases (projectionValue 2 xs)
      (fun q => Fin.elim0 q))) i
  exact conjunctionAccept (applicationCheck p L) (hopCheck h L U) xs checkedApp checkedHop

#print axioms exact_BetaTargetIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroProofV1
