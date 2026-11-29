module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
  (fusionBelowRawRename fusionBoundPolicyRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
  (exact_MatrixFusionChild exact_MatrixFusionParent)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 600000 in
theorem exact_MatrixFusionCons : MatrixFusionCons := by
  intro F G J B α Γ head tail env arg pushed depth intermediate result raw earlier policy
  let A := matrixColumnReport false F env (suc depth) raw intermediate ⊓
    matrixColumnReport false J pushed depth raw result
  let Δ := A :: Γ
  let goal := matrixColumnReport false G arg depth intermediate result
  have observed : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport false F env (suc depth) raw intermediate) :=
    ⟨Derivation.conjunctionLeft observed⟩
  have lo : D B Δ (matrixColumnReport false J pushed depth raw result) :=
    ⟨Derivation.conjunctionRight observed⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixFusionChild true F G J B α Δ raw head env arg pushed depth goal
    (exact_OpenRawConsBounds B α Δ head tail).1 (withHyp earlier A) (withHyp policy A)
  intro β j Θ h₀ l₀ keep high₀ low₀ middle₀
  let q0 := head.relabel j
  let q1 := tail.relabel j
  let e := env.relabel j
  let a := arg.relabel j
  let p := pushed.relabel j
  let d := depth.relabel j
  let source := rawCons q0 q1
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,rawConsRename,sucRelabel] at big small
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [fusionBelowRawRename,raw,rawConsRename] at prec
  have localPolicy := renameInto (withHyp policy A) j Θ keep
  rw [fusionBoundPolicyRename] at localPolicy
  apply exact_MatrixFusionChild false F G J B β Θ source q1 e a p d (goal.relabel j)
    (exact_OpenRawConsBounds B β Θ q0 q1).2 prec localPolicy
  intro γ k Ω h₁ l₁ stay high₁ low₁ middle₁
  have high₀' := renameInto high₀ k Ω stay
  have low₀' := renameInto low₀ k Ω stay
  have middle₀' := renameInto middle₀ k Ω stay
  simp only [matrixColumnReportRename,sucRelabel] at high₀' low₀' middle₀'
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,rawConsRename] at up down
  let raw' := rawCons (q0.relabel k) (q1.relabel k)
  let live := rawCons (h₀.relabel k) h₁
  let image := rawCons (l₀.relabel k) l₁
  have first := exact_MatrixProjectedCons F B γ Ω (e.relabel k) (suc (d.relabel k))
    (q0.relabel k) (q1.relabel k) (h₀.relabel k) h₁ high₀' high₁
  have last := exact_MatrixProjectedCons J B γ Ω (p.relabel k) (d.relabel k)
    (q0.relabel k) (q1.relabel k) (l₀.relabel k) l₁ low₀' low₁
  have middle := exact_MatrixProjectedCons G B γ Ω (a.relabel k) (d.relabel k)
    (h₀.relabel k) h₁ (l₀.relabel k) l₁ middle₀' middle₁
  have complete := exact_MatrixFusionParent false F G J B γ Ω raw'
    (e.relabel k) (a.relabel k) (p.relabel k) (d.relabel k)
    live image ((intermediate.relabel j).relabel k) ((result.relabel j).relabel k)
    first last middle up down
  simpa only [goal,matrixColumnReportRename] using complete

set_option maxHeartbeats 600000 in
theorem exact_MatrixFusionOrdinary : MatrixFusionOrdinary := by
  intro F G J B α Γ head args env arg pushed depth intermediate result raw earlier policy
  let A := matrixColumnReport true F env (suc depth) raw intermediate ⊓
    matrixColumnReport true J pushed depth raw result
  let Δ := A :: Γ
  let goal := matrixColumnReport true G arg depth intermediate result
  have observed : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport true F env (suc depth) raw intermediate) :=
    ⟨Derivation.conjunctionLeft observed⟩
  have lo : D B Δ (matrixColumnReport true J pushed depth raw result) :=
    ⟨Derivation.conjunctionRight observed⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixFusionChild false F G J B α Δ raw args env arg pushed depth goal
    (exact_CancellationFieldRank 4 args [head,args] (by simp)) (withHyp earlier A) (withHyp policy A)
  intro β j Θ h₀ l₀ keep high₀ low₀ middle₀
  let f0 := head.relabel j
  let q0 := args.relabel j
  let e := env.relabel j
  let a := arg.relabel j
  let p := pushed.relabel j
  let d := depth.relabel j
  let source := namedTerm 4 f0 q0
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,namedRename,sucRelabel] at big small
  have first := exact_MatrixProjectedOrdinary F B β Θ e (suc d) f0 q0 h₀ high₀
  have last := exact_MatrixProjectedOrdinary J B β Θ p d f0 q0 l₀ low₀
  have middle := exact_MatrixProjectedOrdinary G B β Θ a d f0 h₀ l₀ middle₀
  have complete := exact_MatrixFusionParent true F G J B β Θ source e a p d
    (namedTerm 4 f0 h₀) (namedTerm 4 f0 l₀)
    (intermediate.relabel j) (result.relabel j) first last middle big small
  simpa only [goal,matrixColumnReportRename] using complete

set_option maxHeartbeats 600000 in
theorem exact_MatrixFusionNumbered : MatrixFusionNumbered := by
  intro F G J B α Γ head ty ident left right env arg pushed depth intermediate result raw earlier policy
  let A := matrixColumnReport true F env (suc depth) raw intermediate ⊓
    matrixColumnReport true J pushed depth raw result
  let Δ := A :: Γ
  let goal := matrixColumnReport true G arg depth intermediate result
  have observed : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport true F env (suc depth) raw intermediate) :=
    ⟨Derivation.conjunctionLeft observed⟩
  have lo : D B Δ (matrixColumnReport true J pushed depth raw result) :=
    ⟨Derivation.conjunctionRight observed⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixFusionChild false F G J B α Δ raw left env arg pushed depth goal
    (exact_CancellationFieldRank 5 left [head,ty,ident,left,right] (by simp)) (withHyp earlier A) (withHyp policy A)
  intro β j Θ h₀ l₀ keep high₀ low₀ middle₀
  let f0 := head.relabel j
  let f1 := ty.relabel j
  let f2 := ident.relabel j
  let q0 := left.relabel j
  let q1 := right.relabel j
  let e := env.relabel j
  let a := arg.relabel j
  let p := pushed.relabel j
  let d := depth.relabel j
  let source := numberedTerm f0 f1 f2 q0 q1
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,numberedRename,sucRelabel] at big small
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [fusionBelowRawRename,raw,numberedRename] at prec
  have localPolicy := renameInto (withHyp policy A) j Θ keep
  rw [fusionBoundPolicyRename] at localPolicy
  apply exact_MatrixFusionChild false F G J B β Θ source q1 e a p d (goal.relabel j)
    (exact_CancellationFieldRank 5 q1 [f0,f1,f2,q0,q1] (by simp)) prec localPolicy
  intro γ k Ω h₁ l₁ stay high₁ low₁ middle₁
  have high₀' := renameInto high₀ k Ω stay
  have low₀' := renameInto low₀ k Ω stay
  have middle₀' := renameInto middle₀ k Ω stay
  simp only [matrixColumnReportRename,sucRelabel] at high₀' low₀' middle₀'
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,numberedRename] at up down
  let raw' := numberedTerm (f0.relabel k) (f1.relabel k) (f2.relabel k) (q0.relabel k) (q1.relabel k)
  let live := numberedTerm (f0.relabel k) (f1.relabel k) (f2.relabel k) (h₀.relabel k) h₁
  let image := numberedTerm (f0.relabel k) (f1.relabel k) (f2.relabel k) (l₀.relabel k) l₁
  have first := exact_MatrixProjectedNumbered F B γ Ω (e.relabel k) (suc (d.relabel k))
    (f0.relabel k) (f1.relabel k) (f2.relabel k) (q0.relabel k) (q1.relabel k) (h₀.relabel k) h₁ high₀' high₁
  have last := exact_MatrixProjectedNumbered J B γ Ω (p.relabel k) (d.relabel k)
    (f0.relabel k) (f1.relabel k) (f2.relabel k) (q0.relabel k) (q1.relabel k) (l₀.relabel k) l₁ low₀' low₁
  have middle := exact_MatrixProjectedNumbered G B γ Ω (a.relabel k) (d.relabel k)
    (f0.relabel k) (f1.relabel k) (f2.relabel k) (h₀.relabel k) h₁ (l₀.relabel k) l₁ middle₀' middle₁
  have complete := exact_MatrixFusionParent true F G J B γ Ω raw'
    (e.relabel k) (a.relabel k) (p.relabel k) (d.relabel k)
    live image ((intermediate.relabel j).relabel k) ((result.relabel j).relabel k)
    first last middle up down
  simpa only [goal,matrixColumnReportRename] using complete

set_option maxHeartbeats 600000 in
theorem exact_MatrixFusionApplication : MatrixFusionApplication := by
  intro F G J B α Γ dom cod fn parameter env arg pushed depth intermediate result raw earlier policy
  let A := matrixColumnReport true F env (suc depth) raw intermediate ⊓
    matrixColumnReport true J pushed depth raw result
  let Δ := A :: Γ
  let goal := matrixColumnReport true G arg depth intermediate result
  have observed : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  have hi : D B Δ (matrixColumnReport true F env (suc depth) raw intermediate) :=
    ⟨Derivation.conjunctionLeft observed⟩
  have lo : D B Δ (matrixColumnReport true J pushed depth raw result) :=
    ⟨Derivation.conjunctionRight observed⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply exact_MatrixFusionChild true F G J B α Δ raw fn env arg pushed depth goal
    (exact_CancellationFieldRank 6 fn [dom,cod,fn,parameter] (by simp)) (withHyp earlier A) (withHyp policy A)
  intro β j Θ h₀ l₀ keep high₀ low₀ middle₀
  let f0 := dom.relabel j
  let f1 := cod.relabel j
  let q0 := fn.relabel j
  let q1 := parameter.relabel j
  let e := env.relabel j
  let a := arg.relabel j
  let p := pushed.relabel j
  let d := depth.relabel j
  let source := auxiliaryTerm f0 f1 q0 q1
  have big := renameInto hi j Θ keep
  have small := renameInto lo j Θ keep
  simp only [matrixColumnReportRename,raw,auxiliaryRename,sucRelabel] at big small
  have prec := renameInto (withHyp earlier A) j Θ keep
  simp only [fusionBelowRawRename,raw,auxiliaryRename] at prec
  have localPolicy := renameInto (withHyp policy A) j Θ keep
  rw [fusionBoundPolicyRename] at localPolicy
  apply exact_MatrixFusionChild true F G J B β Θ source q1 e a p d (goal.relabel j)
    (exact_CancellationFieldRank 6 q1 [f0,f1,q0,q1] (by simp)) prec localPolicy
  intro γ k Ω h₁ l₁ stay high₁ low₁ middle₁
  have high₀' := renameInto high₀ k Ω stay
  have low₀' := renameInto low₀ k Ω stay
  have middle₀' := renameInto middle₀ k Ω stay
  simp only [matrixColumnReportRename,sucRelabel] at high₀' low₀' middle₀'
  have up := renameInto big k Ω stay
  have down := renameInto small k Ω stay
  simp only [matrixColumnReportRename,sucRelabel,auxiliaryRename] at up down
  let raw' := auxiliaryTerm (f0.relabel k) (f1.relabel k) (q0.relabel k) (q1.relabel k)
  let live := auxiliaryTerm (f0.relabel k) (f1.relabel k) (h₀.relabel k) h₁
  let image := auxiliaryTerm (f0.relabel k) (f1.relabel k) (l₀.relabel k) l₁
  have first := exact_MatrixProjectedApplication F B γ Ω (e.relabel k) (suc (d.relabel k))
    (f0.relabel k) (f1.relabel k) (q0.relabel k) (q1.relabel k) (h₀.relabel k) h₁ high₀' high₁
  have last := exact_MatrixProjectedApplication J B γ Ω (p.relabel k) (d.relabel k)
    (f0.relabel k) (f1.relabel k) (q0.relabel k) (q1.relabel k) (l₀.relabel k) l₁ low₀' low₁
  have middle := exact_MatrixProjectedApplication G B γ Ω (a.relabel k) (d.relabel k)
    (f0.relabel k) (f1.relabel k) (h₀.relabel k) h₁ (l₀.relabel k) l₁ middle₀' middle₁
  have complete := exact_MatrixFusionParent true F G J B γ Ω raw'
    (e.relabel k) (a.relabel k) (p.relabel k) (d.relabel k)
    live image ((intermediate.relabel j).relabel k) ((result.relabel j).relabel k)
    first last middle up down
  simpa only [goal,matrixColumnReportRename] using complete

#print axioms exact_MatrixFusionCons
#print axioms exact_MatrixFusionOrdinary
#print axioms exact_MatrixFusionNumbered
#print axioms exact_MatrixFusionApplication

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionConstructorsProofV1
