module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicDirectRulesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicShapeDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopAddressProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectTargetCarrierProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardSyntaxProof

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 f1c591e9250792565356cb2b5096ca4b5da4300f80f7d1875eff3eb987f53cee.
Erase only the physical raw checker inside the actual wrapped direct report. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalControlGraphSupportProof (equalEqn headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralAddressedChildReportsProof (S hop)
open NumberedWindowInternalNeutralFactsTargets (atom direct)
open NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof (exact_OpenPhysicalUnderlyingReports)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAtomicRawShapeProof
  (freeTerm bottomTerm exact_OpenLiteralGuardedFreeRawTarget exact_OpenLiteralGuardedBottomRawReject)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (D)
open NumberedWindowInternalLiteralAtomicLeastShapeProof
  (freeAtom bottomAtom queryAtInput queryAtOutput exact_OpenLiteralAtomicGuardedLeastSingleton)
open NumberedWindowInternalLiteralAtomicAddressReportProof
  (renameAddress renameBottom renameFree alignSource rebuildAddress replaceRawSource)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open ID1Completion.InternalComputabilityDownwardSyntaxProof (edgeRename)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalAtomicRefinementObjectChecks (exact_OpenAtomicRecognition)
open NumberedWindowInternalAtomicRefinementObjectTargets (packedBottomTerm)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralDirectTargetCarrierProof (exact_OpenDirectTargetCarrier)
open NumberedWindowInternalLiteralNeutralAtomProof
  (exact_OpenLiteralBottomNeutral exact_OpenLiteralVariableNeutral neutralSource)
open NumberedWindowInternalLiteralNeutralResidualProof (exact_LiteralArithmeticFromResidual)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalOriginalFirstHopAddressProof (exact_OrdinaryFirstHop)
open Paper16AccessibilityMilestoneWrappedJoinedArithmeticTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)

private theorem rawComesFromAtom (L : Program 3) (c t q before atom : OTerm α)
    (shape : D B Γ (eqn before atom)) (recognized : D B Γ (unary atomicTest (suc z) atom))
    (held : D B Γ (programGraph (guardedLeast L) (suc before) ![c,t,q])) : D B Γ (eqn q atom) := by
  obtain ⟨same⟩ := shape
  have checked : D B Γ (unary atomicTest (suc z) before) :=
    headTransport atomicTest (suc z) atom before ![] ⟨symm same⟩ recognized
  obtain ⟨atBefore⟩ := exact_OpenLiteralAtomicGuardedLeastSingleton L c t q before held
    (queryAtOutput q before checked)
  exact ⟨trans atBefore same⟩

private theorem targetStaysAtom (L : Program 3) (c t r after atom : OTerm α)
    (shape : D B Γ (eqn r atom)) (recognized : D B Γ (unary atomicTest (suc z) atom))
    (held : D B Γ (programGraph (guardedLeast L) (suc after) ![c,t,r])) : D B Γ (eqn after atom) := by
  obtain ⟨same⟩ := shape
  have checked : D B Γ (unary atomicTest (suc z) r) :=
    headTransport atomicTest (suc z) atom r ![] ⟨symm same⟩ recognized
  obtain ⟨equal⟩ := exact_OpenLiteralAtomicGuardedLeastSingleton L c t r after held
    (queryAtInput r after checked)
  exact ⟨trans (symm equal) same⟩

/-- Rule for a literal bottom address in the actual installed
atom-guarded direct graph. The least report, not a numerical type
claim, forces the input of the raw callback to be that bottom. -/
private theorem bottomNoDirect (i cv tv : Program 1) (raw wrapped : Program 5)
    (L : Program 3) (c : Nat) (x y ctx t : OTerm α) :
    let L' := guardedLeast L
    let R := rawWithTarget i cv tv wrapped L'
    let data := S i cv tv R L'
    let B := sourceBody data c
    RawFunctionExtension (guardedRaw raw) wrapped →
    D B Γ (eqn x (addressTerm ctx t (bottomTerm t))) →
    D B Γ (direct data (hop cv tv R L') c x y) → D B Γ ⊥ := by
  intro L' R data B extension shape edge
  apply exact_OpenPhysicalUnderlyingReports i cv tv wrapped L' c x y ⊥ edge
  intro β j Δ sc st before after cert q w r keep source _ _ _ _ calls
  have part := renameInto shape j Δ keep
  simp only [eqnRelabel,renameAddress,renameBottom] at part
  have aligned := alignSource (x.relabel j) (ctx.relabel j) (t.relabel j) (bottomTerm (t.relabel j))
    sc st before part source
  obtain ⟨row⟩ := calls
  let reports := Derivation.conjunctionRight row
  have origin := rawComesFromAtom L sc st q before (bottomTerm (t.relabel j))
    aligned.2.2 (bottomAtom (t.relabel j))
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reports)⟩
  have erased := extension.erase B β Δ sc st q w r ⟨Derivation.conjunctionLeft reports⟩
  have actual := replaceRawSource (guardedRaw raw) sc st q (bottomTerm (t.relabel j)) w r
    origin erased
  exact exact_OpenLiteralGuardedBottomRawReject raw sc st (t.relabel j) w r actual

/-- Rule for a literal free address in the same actual direct graph.
The raw target is its exact same-type bottom, and the second literal
least test forces that target to stay the bottom address, including
the original packed context and result type. -/
private theorem freeDirectBottom (i cv tv : Program 1) (raw wrapped : Program 5)
    (L : Program 3) (c : Nat) (x y ctx t n : OTerm α) :
    let L' := guardedLeast L
    let R := rawWithTarget i cv tv wrapped L'
    let data := S i cv tv R L'
    let B := sourceBody data c
    RawFunctionExtension (guardedRaw raw) wrapped →
    D B Γ (eqn x (addressTerm ctx t (freeTerm t n))) →
    D B Γ (direct data (hop cv tv R L') c x y) →
    D B Γ (eqn y (addressTerm ctx t (bottomTerm t))) := by
  intro L' R data B extension shape edge
  apply exact_OpenPhysicalUnderlyingReports i cv tv wrapped L' c x y
    (eqn y (addressTerm ctx t (bottomTerm t))) edge
  intro β j Δ sc st before after cert q w r keep source target _ _ _ calls
  rw [eqnRelabel,renameAddress,renameBottom]
  let ty := t.relabel j
  let name := n.relabel j
  have part := renameInto shape j Δ keep
  simp only [eqnRelabel,renameAddress,renameFree] at part
  have aligned := alignSource (x.relabel j) (ctx.relabel j) ty (freeTerm ty name)
    sc st before part source
  obtain ⟨row⟩ := calls
  let reports := Derivation.conjunctionRight row
  let queries := Derivation.conjunctionRight reports
  have origin := rawComesFromAtom L sc st q before (freeTerm ty name) aligned.2.2
    (freeAtom ty name) ⟨Derivation.conjunctionLeft queries⟩
  have erased := extension.erase B β Δ sc st q w r ⟨Derivation.conjunctionLeft reports⟩
  have actual := replaceRawSource (guardedRaw raw) sc st q (freeTerm ty name) w r
    origin erased
  have rawFinal := exact_OpenLiteralGuardedFreeRawTarget raw sc st ty name w r actual
  have final := targetStaysAtom L sc st r after (bottomTerm ty) rawFinal (bottomAtom ty)
    ⟨Derivation.conjunctionRight queries⟩
  exact rebuildAddress (y.relabel j) sc st after (ctx.relabel j) ty (bottomTerm ty)
    target aligned.1 aligned.2.1 final

theorem exact_OpenWrappedAtomicSteps : OpenWrappedAtomicSteps := by
  intro i cv tv raw wrapped L L' data H extension c α Γ x y
  let B := sourceBody data c
  constructor
  · intro shape edge
    apply exact_OpenLiteralAtomicShapeDecode 3 0 x ⊥ shape
    intro β j Δ ctx t tail keep size literal
    rcases tail with _ | ⟨a,rest⟩ <;> simp at size
    have actual := renameInto edge j Δ keep
    simp only [direct,edgeRename] at actual
    exact bottomNoDirect i cv tv raw wrapped L c (x.relabel j) (y.relabel j)
      ctx t extension literal actual
  · intro shape edge
    apply exact_OpenLiteralAtomicShapeDecode 0 1 x (atom bottomSource y) shape
    intro β j Δ ctx t tail keep size literal
    rcases tail with _ | ⟨n,_ | ⟨a,rest⟩⟩ <;> simp at size
    rw [atomRename]
    have actual := renameInto edge j Δ keep
    simp only [direct,edgeRename] at actual
    have result := freeDirectBottom i cv tv raw wrapped L c (x.relabel j)
      (y.relabel j) ctx t n extension literal actual
    have asShape : D B Δ (equal (y.relabel j) (packedBottomTerm ctx t)) := by
      rw [equalEqn]
      exact result
    obtain ⟨star⟩ := exact_OpenAtomicRecognition.2 B β Δ (y.relabel j) ctx t asShape
    exact ⟨Derivation.conjunctionRight star⟩


theorem exact_OpenWrappedArithmetic : OpenWrappedArithmetic := by
  intro i cv tv raw wrapped L p c L' data H extension inversion output
  apply exact_LiteralArithmeticFromResidual i cv tv wrapped L' p neutralSource bottomSource c
  · exact ⟨fun k α Γ x y => exact_OrdinaryFirstHop i cv tv (rawWithTarget i cv tv wrapped L') L' k α Γ x y,
      fun k α Γ x y => exact_OpenDirectTargetCarrier i cv tv wrapped L' k x y⟩
  · refine ⟨fun α Γ x => exact_OpenLiteralBottomNeutral x, ?_,
      fun α Γ x => exact_OpenLiteralVariableNeutral x, ?_,
      fun α Γ x u t _ => output α Γ x u t, inversion⟩
    · intro α Γ x y
      exact (exact_OpenWrappedAtomicSteps i cv tv raw wrapped L extension c α Γ x y).1
    · intro α Γ x y
      exact (exact_OpenWrappedAtomicSteps i cv tv raw wrapped L extension c α Γ x y).2

#print axioms exact_OpenWrappedAtomicSteps
#print axioms exact_OpenWrappedArithmetic

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticProofV1
