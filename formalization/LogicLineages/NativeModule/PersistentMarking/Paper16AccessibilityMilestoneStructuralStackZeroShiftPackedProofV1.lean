module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Select each original term constructor using the actual smaller matrix reports.
Frozen target SHA-256 `f7a2489d265292e4aff26bc0d015c14efd0572de81bb4bfdc2c5be958332ad24`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftPackedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
  (exact_GuardLambda exact_GuardOrdinary exact_GuardNumbered exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftScopeProofV1 (exact_ZeroAtEarlier zeroEarlierRename)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftBoundProofV1 (exact_ZeroShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
  (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev D (B : Positive (Fin 1)) (Γ : List (Formula α)) (q : Formula α) :=
  Nonempty (Derivation B Γ q)

private theorem termBelow (T A : Program 1) (raw child cutoff : OTerm α)
    (smaller : D B Γ (ltF child raw)) (early : D B Γ (zeroEarlier T A raw))
    (ok : D B Γ (valid T child)) : D B Γ (zeroTerm cutoff child) := by
  obtain ⟨laws⟩ := exact_ZeroAtEarlier T A raw child cutoff smaller early
  exact ok.map (Derivation.implicationElimination (.conjunctionLeft laws))

private theorem listBelow (T A : Program 1) (raw child cutoff : OTerm α)
    (smaller : D B Γ (ltF child raw)) (early : D B Γ (zeroEarlier T A raw))
    (ok : D B Γ (valid A child)) : D B Γ (zeroArgs cutoff child) := by
  obtain ⟨laws⟩ := exact_ZeroAtEarlier T A raw child cutoff smaller early
  exact ok.map (Derivation.implicationElimination (.conjunctionRight laws))

private theorem zeroLambda (Ann Ty Head Arrow : Program 1) (cutoff dm child : OTerm α) :
    let raw := lambdaTerm dm child
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid T raw) → D B Γ (zeroTerm cutoff raw) := by
  intro raw T A earlier accepted
  apply programCases Ann ![child] (zeroTerm cutoff raw)
  intro β j Δ c keep ann
  simp only [oneRename] at ann
  let d := dm.relabel j
  let q := child.relabel j
  let k := cutoff.relabel j
  let parent := lambdaTerm d q
  have prior := renameInto earlier j Δ keep
  have validAt := renameInto accepted j Δ keep
  simp only [zeroEarlierRename,raw,lambdaRename] at prior
  simp only [valid,programRename,oneRename,raw,lambdaRename,sucRelabel,zRelabel] at validAt
  obtain ⟨pieces⟩ := (exact_GuardLambda Ann Ty Head Arrow B β Δ d q c ann).mp validAt
  have smaller := exact_PackedRawFieldBound B β Δ (numeral 2) [d,q] q (by simp)
  have body := termBelow T A parent q (suc k) smaller prior
    ⟨.conjunctionRight (.conjunctionRight pieces)⟩
  simp only [zeroTerm,matrixShiftValue,programRename,tripleInputsRename,sucRelabel,zRelabel,raw,lambdaRename]
  exact exact_MatrixProjectedLambda matrixShiftBound z k d q q body

private theorem zeroOrdinary (Ann Ty Head Arrow : Program 1) (cutoff h bs : OTerm α) :
    let raw := ordinaryKey h bs
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid T raw) → D B Γ (zeroTerm cutoff raw) := by
  intro raw T A earlier accepted
  obtain ⟨pieces⟩ := (exact_GuardOrdinary Ann Ty Head Arrow B α Γ h bs).mp accepted
  have smaller := exact_PackedRawFieldBound B α Γ (numeral 4) [h,bs] bs (by simp)
  have child := listBelow T A raw bs cutoff smaller earlier ⟨.conjunctionRight pieces⟩
  exact exact_MatrixProjectedOrdinary matrixShiftBound B α Γ z cutoff h bs bs child

private theorem zeroNumbered (Ann Ty Head Arrow : Program 1) (cutoff h t m bs es : OTerm α) :
    let raw := numberedTerm h t m bs es
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid T raw) → D B Γ (zeroTerm cutoff raw) := by
  intro raw T A earlier accepted
  obtain ⟨pieces⟩ := (exact_GuardNumbered Ann Ty Head Arrow B α Γ h t m bs es).mp accepted
  let core := Derivation.conjunctionRight (Derivation.conjunctionRight pieces)
  have sb := exact_PackedRawFieldBound B α Γ (numeral 5) [h,t,m,bs,es] bs (by simp)
  have se := exact_PackedRawFieldBound B α Γ (numeral 5) [h,t,m,bs,es] es (by simp)
  have lb := listBelow T A raw bs cutoff sb earlier ⟨.conjunctionLeft core⟩
  have le := listBelow T A raw es cutoff se earlier ⟨.conjunctionRight core⟩
  exact exact_MatrixProjectedNumbered matrixShiftBound B α Γ z cutoff h t m bs es bs es lb le

private theorem zeroApplication (Ann Ty Head Arrow : Program 1) (cutoff d c f a : OTerm α) :
    let raw := auxiliaryTerm d c f a
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    D B Γ (zeroEarlier T A raw) → D B Γ (valid T raw) → D B Γ (zeroTerm cutoff raw) := by
  intro raw T A earlier accepted
  obtain ⟨pieces⟩ := (exact_GuardApplication Ann Ty Head Arrow B α Γ d c f a).mp accepted
  let core := Derivation.conjunctionRight (Derivation.conjunctionRight pieces)
  have sf := exact_PackedRawFieldBound B α Γ (numeral 6) [d,c,f,a] f (by simp)
  have sa := exact_PackedRawFieldBound B α Γ (numeral 6) [d,c,f,a] a (by simp)
  have lf := termBelow T A raw f cutoff sf earlier ⟨.conjunctionLeft core⟩
  have la := termBelow T A raw a cutoff sa earlier ⟨.conjunctionRight core⟩
  exact exact_MatrixProjectedApplication matrixShiftBound B α Γ z cutoff d c f a f a lf la

theorem exact_ZeroShiftPackedTerm : ZeroShiftPackedTerm := by
  intro Ann Ty Head Arrow B α Γ tag arity fields cutoff T A raw inLayout length earlier accepted
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at inLayout
  rcases inLayout with p | p | p | p | p | p | p
  all_goals obtain ⟨tagEq,arityEq⟩ := Prod.mk.inj p
  all_goals (have count := length.trans arityEq; clear length; subst tag; subst arity)
  · rcases fields with _ | ⟨t,_ | ⟨k,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact (exact_MatrixRetainedAtoms matrixShiftBound B α Γ z cutoff t).1 k
  · rcases fields with _ | ⟨t,_ | ⟨i,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact exact_ZeroShiftBound B α Γ cutoff t i
  · rcases fields with _ | ⟨d,_ | ⟨q,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact zeroLambda Ann Ty Head Arrow cutoff d q earlier accepted
  · rcases fields with _ | ⟨t,_ | ⟨x,xs⟩⟩
    all_goals try simp at count
    exact (exact_MatrixRetainedAtoms matrixShiftBound B α Γ z cutoff t).2
  · rcases fields with _ | ⟨h,_ | ⟨bs,_ | ⟨x,xs⟩⟩⟩
    all_goals try simp at count
    exact zeroOrdinary Ann Ty Head Arrow cutoff h bs earlier accepted
  · rcases fields with _ | ⟨h,_ | ⟨t,_ | ⟨m,_ | ⟨bs,_ | ⟨es,_ | ⟨x,xs⟩⟩⟩⟩⟩⟩
    all_goals try simp at count
    exact zeroNumbered Ann Ty Head Arrow cutoff h t m bs es earlier accepted
  · rcases fields with _ | ⟨d,_ | ⟨c,_ | ⟨f,_ | ⟨a,_ | ⟨x,xs⟩⟩⟩⟩⟩
    all_goals try simp at count
    exact zeroApplication Ann Ty Head Arrow cutoff d c f a earlier accepted

#print axioms exact_ZeroShiftPackedTerm

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftPackedProofV1
