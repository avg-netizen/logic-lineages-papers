module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
  (exact_LexicalSlotNewest exact_LexicalSlotOlder)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
  (exact_LexicalRequirementsNil exact_LexicalRequirementsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayReportProofV1
  (exact_OpenDischargedHolds exact_OpenDischargedRejects)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem weakenTo {Δ : List (Formula α)} {P : Formula α}
    (h : D B Γ P) (keep : ∀ p ∈ Γ, p ∈ Δ) : D B Δ P :=
  h.map (Derivation.weakening keep)

private theorem replayIntro (raw binder ctx : OTerm α)
    (forward : ∀ (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (requirementsHold raw (rawCons binder ctx)) → D B Δ (dischargedHolds raw binder ctx))
    (backward : ∀ (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (dischargedHolds raw binder ctx) → D B Δ (requirementsHold raw (rawCons binder ctx))) :
    D B Γ (lexicalReplay raw binder ctx) := by
  let L := requirementsHold raw (rawCons binder ctx)
  let R := dischargedHolds raw binder ctx
  have f := forward (L :: Γ) (fun _ h => List.mem_cons_of_mem _ h)
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have b := backward (R :: Γ) (fun _ h => List.mem_cons_of_mem _ h)
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact andIntro (f.map Derivation.implicationIntroduction) (b.map Derivation.implicationIntroduction)

private theorem useReplay (raw binder ctx : OTerm α) (law : D B Γ (lexicalReplay raw binder ctx)) :
    D B Γ (requirementsHold raw (rawCons binder ctx)) ↔ D B Γ (dischargedHolds raw binder ctx) := by
  obtain ⟨point⟩ := law
  exact ⟨fun h => h.map (Derivation.implicationElimination (Derivation.conjunctionLeft point)),
    fun h => h.map (Derivation.implicationElimination (Derivation.conjunctionRight point))⟩

theorem exact_LexicalReplayNil (raw binder ctx : OTerm α) (zero : D B Γ (eqn raw z)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  have input : D B Γ (requirementsHold raw (rawCons binder ctx)) :=
    headTransport requirementCheck (suc z) z raw ![rawCons binder ctx] (zero.map symm)
      (exact_LexicalRequirementsNil B α Γ (rawCons binder ctx))
  have dischargedNil : D B Γ (discharged raw binder (suc z)) :=
    headTransport requirementDischarge (suc z) z raw ![binder] (zero.map symm)
      (exact_LexicalDischargeNil B α Γ binder)
  have output := (exact_OpenDischargedHolds B α Γ raw binder ctx z dischargedNil).2
    (exact_LexicalRequirementsNil B α Γ ctx)
  exact replayIntro raw binder ctx (fun _ keep _ => weakenTo output keep)
    (fun _ keep _ => weakenTo input keep)

private theorem impossible (raw binder ctx : OTerm α)
    (failed : D B Γ (discharged raw binder z))
    (noSource : ∀ (Δ : List (Formula α)), (∀ p ∈ Γ, p ∈ Δ) →
      D B Δ (requirementsHold raw (rawCons binder ctx)) → D B Δ (⊥ : Formula α)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  apply replayIntro raw binder ctx
  · intro Δ keep source
    exact (noSource Δ keep source).map Derivation.explosion
  · intro Δ keep admitted
    exact (exact_OpenDischargedRejects B α Δ raw binder ctx (weakenTo failed keep) admitted).map
      Derivation.explosion

theorem exact_LexicalReplayZeroTail (raw entry tail binder idx ty ctx : OTerm α)
    (cell : D B Γ (consGraph raw entry tail)) (pair : D B Γ (requirementEntry entry idx ty))
    (law : D B Γ (lexicalReplay tail binder ctx)) (empty : D B Γ (discharged tail binder z)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  apply impossible raw binder ctx (exact_LexicalDischargeZeroTail B α Γ raw entry tail binder cell empty)
  intro Δ keep source
  have headAndTail := (exact_LexicalRequirementsCons B α Δ entry raw tail idx ty (rawCons binder ctx)
    (weakenTo cell keep) (weakenTo pair keep)).1 source
  have tailSeen := (useReplay tail binder ctx (weakenTo law keep)).1 (andRight headAndTail)
  exact exact_OpenDischargedRejects B α Δ tail binder ctx (weakenTo empty keep) tailSeen

theorem exact_LexicalReplayNewestReject (raw entry tail binder ty ctx selected : OTerm α)
    (cell : D B Γ (consGraph raw entry tail)) (pair : D B Γ (requirementEntry entry z ty))
    (tailOut : D B Γ (discharged tail binder (suc selected)))
    (different : D B Γ (eqn ty binder).not) :
    D B Γ (lexicalReplay raw binder ctx) := by
  have failed := (exact_LexicalDischargeNewest B α Γ raw entry tail binder ty selected cell pair tailOut).2
    different
  apply impossible raw binder ctx failed
  intro Δ keep source
  have headAndTail := (exact_LexicalRequirementsCons B α Δ entry raw tail z ty (rawCons binder ctx)
    (weakenTo cell keep) (weakenTo pair keep)).1 source
  have same := (exact_LexicalSlotNewest B α Δ binder ctx ty).1 (andLeft headAndTail)
  obtain ⟨no⟩ := weakenTo different keep
  obtain ⟨yes⟩ := same
  exact ⟨Derivation.implicationElimination no (symm yes)⟩

private theorem earlierHolds (tail binder ctx selected : OTerm α)
    (law : D B Γ (lexicalReplay tail binder ctx))
    (discharge : D B Γ (discharged tail binder (suc selected))) :
    D B Γ (requirementsHold tail (rawCons binder ctx)) ↔ D B Γ (requirementsHold selected ctx) :=
  (useReplay tail binder ctx law).trans (exact_OpenDischargedHolds B α Γ tail binder ctx selected discharge)

theorem exact_LexicalReplayNewest (raw entry tail binder ty ctx selected : OTerm α)
    (cell : D B Γ (consGraph raw entry tail)) (pair : D B Γ (requirementEntry entry z ty))
    (law : D B Γ (lexicalReplay tail binder ctx)) (tailOut : D B Γ (discharged tail binder (suc selected)))
    (same : D B Γ (eqn ty binder)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  have parent := (exact_LexicalDischargeNewest B α Γ raw entry tail binder ty selected cell pair tailOut).1 same
  apply replayIntro raw binder ctx
  · intro Δ keep source
    have src := (exact_LexicalRequirementsCons B α Δ entry raw tail z ty (rawCons binder ctx)
      (weakenTo cell keep) (weakenTo pair keep)).1 source
    have out := (earlierHolds tail binder ctx selected (weakenTo law keep) (weakenTo tailOut keep)).1
      (andRight src)
    exact (exact_OpenDischargedHolds B α Δ raw binder ctx selected (weakenTo parent keep)).2 out
  · intro Δ keep result
    have out := (exact_OpenDischargedHolds B α Δ raw binder ctx selected (weakenTo parent keep)).1 result
    have prior := (earlierHolds tail binder ctx selected (weakenTo law keep) (weakenTo tailOut keep)).2 out
    have slot := (exact_LexicalSlotNewest B α Δ binder ctx ty).2 ((weakenTo same keep).map symm)
    exact (exact_LexicalRequirementsCons B α Δ entry raw tail z ty (rawCons binder ctx)
      (weakenTo cell keep) (weakenTo pair keep)).2 (andIntro slot prior)

set_option maxHeartbeats 510000 in
theorem exact_LexicalReplayOlder (raw entry tail binder idx ty ctx selected entry' output : OTerm α)
    (cell : D B Γ (consGraph raw entry tail)) (pair : D B Γ (requirementEntry entry (suc idx) ty))
    (law : D B Γ (lexicalReplay tail binder ctx)) (tailOut : D B Γ (discharged tail binder (suc selected)))
    (pair' : D B Γ (requirementEntry entry' idx ty)) (cell' : D B Γ (consGraph output entry' selected)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  have parent := exact_LexicalDischargeOlder B α Γ raw entry tail binder idx ty selected entry' output
    cell pair tailOut pair' cell'
  apply replayIntro raw binder ctx
  · intro Δ keep source
    have src := (exact_LexicalRequirementsCons B α Δ entry raw tail (suc idx) ty (rawCons binder ctx)
      (weakenTo cell keep) (weakenTo pair keep)).1 source
    have oldTail := (earlierHolds tail binder ctx selected (weakenTo law keep) (weakenTo tailOut keep)).1
      (andRight src)
    have slot := (exact_LexicalSlotOlder B α Δ idx binder ctx ty).1 (andLeft src)
    have matched := (exact_LexicalRequirementsCons B α Δ entry' output selected idx ty ctx
      (weakenTo cell' keep) (weakenTo pair' keep)).2 (andIntro slot oldTail)
    exact (exact_OpenDischargedHolds B α Δ raw binder ctx output (weakenTo parent keep)).2 matched
  · intro Δ keep result
    have out := (exact_OpenDischargedHolds B α Δ raw binder ctx output (weakenTo parent keep)).1 result
    have after := (exact_LexicalRequirementsCons B α Δ entry' output selected idx ty ctx
      (weakenTo cell' keep) (weakenTo pair' keep)).1 out
    have oldTail := (earlierHolds tail binder ctx selected (weakenTo law keep) (weakenTo tailOut keep)).2
      (andRight after)
    have slot := (exact_LexicalSlotOlder B α Δ idx binder ctx ty).2 (andLeft after)
    exact (exact_LexicalRequirementsCons B α Δ entry raw tail (suc idx) ty (rawCons binder ctx)
      (weakenTo cell keep) (weakenTo pair keep)).2 (andIntro slot oldTail)

#print axioms exact_LexicalReplayNil
#print axioms exact_LexicalReplayZeroTail
#print axioms exact_LexicalReplayNewestReject
#print axioms exact_LexicalReplayNewest
#print axioms exact_LexicalReplayOlder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayRowsProofV1
