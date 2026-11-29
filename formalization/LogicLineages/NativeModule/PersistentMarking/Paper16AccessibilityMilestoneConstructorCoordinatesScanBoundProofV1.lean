module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedCollectionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalAdditionLawsProof (impSubst liftNext varNext)
open ID1Completion.InternalBoundedCollectionSupportProof (leftLtSuccAdd)
open ID1Completion.InternalControlGraphSupportProof
  (valueUnique outputTransport recursionZeroValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z sucSubst sucRelabel nextEmbedding bindEmbedding liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction cancelSuc congSuc addZero sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (scanWitness)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesScanStepProofV2
  (certificateRename scanGraphRename exact_ScanAtCurrent)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp impI mp wk ternaryVecSubst)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev scanTest (d : Program 3) : Program 4 :=
  .composition d ![.projection 2,.projection 0,.projection 3]

private abbrev scanStep (d : Program 3) : Program 4 :=
  branch (normalize (scanTest d)) (.projection 1) (.composition .succ (fun _ : Fin 1 => .projection 0))

private theorem keepOld (d : Program 3) (n s t old : OTerm α)
    (past : D B Γ (scanGraph d n s t old))
    (rejected : D B Γ (checkedCertificate d s t n).not) :
    D B Γ (scanGraph d (suc n) s t old) := by
  let xs : Fin 4 → OTerm α := ![n,old,s,t]
  let P := programGraph (scanTest d) (suc z) xs
  have no : D B Γ P.not := by
    apply impI
    apply mp (wk rejected)
    apply compositionRecover d ![.projection 2,.projection 0,.projection 3] (suc z) xs ![s,n,t] hyp
    intro k
    exact Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 3 xs) (fun i => Fin.elim0 i))) k
  have chosen : D B Γ (programGraph (scanStep d) old xs) :=
    zeroBranchIntro (normalize (scanTest d)) (.projection 1) (.composition .succ (fun _ : Fin 1 => .projection 0))
      old xs (normalizeReject (scanTest d) xs no) (projectionValue 1 xs)
  unfold scanGraph scanWitness programGraph at past ⊢
  unfold programGraph at chosen
  exact recursionSuccessorIntroduction Γ
    (OrdinaryArithmetic.graphFormula (constantZero 2)) (OrdinaryArithmetic.graphFormula (scanStep d))
    old n old ![s,t] past chosen

private theorem belowSuccessor (n : OTerm α) : D B Γ (ltF n (suc n)) := by
  obtain ⟨h⟩ := leftLtSuccAdd (body := B) (Gamma := Γ) n z
  exact ⟨orderRight n (congSuc (addZero n)) h⟩

private theorem nextBound (d : Program 3) (n s t w : OTerm α)
    (prior : D B Γ ((scanGraph d n s t (suc w)).imp (ltF w n)))
    (observed : D B Γ (scanGraph d (suc n) s t (suc w))) :
    D B Γ (ltF w (suc n)) := by
  let checked := checkedCertificate d s t n
  apply byCases checked
  · have hit : D B (checked :: Γ) checked := hyp
    have selected := exact_ScanAtCurrent d B α (checked :: Γ) n s t hit
    obtain ⟨same⟩ := valueUnique (scanWitness d) (suc w) (suc n) ![suc n,s,t] (wk observed) selected
    obtain ⟨less⟩ := belowSuccessor (B := B) (Γ := checked :: Γ) n
    exact ⟨orderLeft (suc n) (ID1Completion.InternalTagArithmeticSupportProof.symm (cancelSuc same)) less⟩
  · let Δ := checked.not :: Γ
    have denied : D B Δ checked.not := hyp
    have ih : D B Δ ((scanGraph d n s t (suc w)).imp (ltF w n)) := wk prior
    have latest : D B Δ (scanGraph d (suc n) s t (suc w)) := wk observed
    apply programCases (scanWitness d) ![n,s,t] (ltF w (suc n))
    intro β j Θ prev keep seen
    rw [tripleInputsRename] at seen
    rw [orderRename,sucRelabel]
    have rejected := renameInto denied j Θ keep
    change D B Θ ((checked.relabel j).not) at rejected
    dsimp only [checked] at rejected
    rw [certificateRename] at rejected
    let a := n.relabel j
    let S := s.relabel j
    let T := t.relabel j
    let W := w.relabel j
    have carries := keepOld d a S T prev seen rejected
    have current := renameInto latest j Θ keep
    simp only [scanGraphRename,sucRelabel] at current
    have eq := valueUnique (scanWitness d) prev (suc W) ![suc a,S,T] carries current
    have old := outputTransport (scanWitness d) prev (suc W) ![a,S,T] eq seen
    have prevRule := renameInto ih j Θ keep
    change D B Θ (((scanGraph d n s t (suc w)).relabel j).imp ((ltF w n).relabel j)) at prevRule
    simp only [scanGraphRename,sucRelabel,orderRename] at prevRule
    exact rightSuccessor W a (mp prevRule old)

private def motive (d : Program 3) (s t w : OTerm α) : Formula (α ⊕ Fin 1) :=
  let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  (scanGraph d n (s.relabel Sum.inl) (t.relabel Sum.inl) (suc (w.relabel Sum.inl))).imp
    (ltF (w.relabel Sum.inl) n)

private theorem motiveInstance (d : Program 3) (s t w n : OTerm α) :
    instantiate (motive d s t w) (emb n) = (scanGraph d n s t (suc w)).imp (ltF w n) := by
  rw [motive,instantiate,bindEmbedding]
  simp only [impSubst,scanGraph,programSubst,sucSubst,ternaryVecSubst,orderSubst,liftBind,varBind]

private theorem motiveSuccessor (d : Program 3) (s t w : OTerm α) :
    successorInstance (motive d s t w) =
      let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
      (scanGraph d (suc n) (s.relabel Sum.inl) (t.relabel Sum.inl) (suc (w.relabel Sum.inl))).imp
        (ltF (w.relabel Sum.inl) (suc n)) := by
  simp only [motive,successorInstance,nextEmbedding,impSubst,scanGraph,programSubst,sucSubst,
    ternaryVecSubst,orderSubst,liftNext,varNext]

theorem exact_ScanBound : ScanBound := by
  intro d B α Γ fuel s t w observed
  let θ := motive d s t w
  have initial : D B Γ (instantiate θ (emb z)) := by
    rw [motiveInstance]
    apply impI
    let P := scanGraph d z s t (suc w)
    have yes : D B (P :: Γ) P := hyp
    have small : D B (P :: Γ) (scanGraph d z s t z) :=
      recursionZeroValue (constantZero 2) (scanStep d) z ![s,t] (constantZeroValue ![s,t])
    obtain ⟨bad⟩ := valueUnique (scanWitness d) (suc w) z ![z,s,t] yes small
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  have step : D B (θ :: Γ.map weaken) (successorInstance θ) := by
    rw [motiveSuccessor]
    apply impI
    let j : α → α ⊕ Fin 1 := Sum.inl
    let n : OTerm (α ⊕ Fin 1) := .var (.inr 0)
    let P := scanGraph d (suc n) (s.relabel j) (t.relabel j) (suc (w.relabel j))
    have seen : D B (P :: θ :: Γ.map weaken) P := hyp
    have ih : D B (P :: θ :: Γ.map weaken) θ := wk hyp
    exact nextBound d n (s.relabel j) (t.relabel j) (w.relabel j) ih seen
  obtain ⟨base⟩ := initial
  obtain ⟨bump⟩ := step
  have checked := Derivation.universalElimination (emb fuel) (natInduction θ base bump)
  rw [motiveInstance] at checked
  exact mp ⟨checked⟩ observed

#print axioms exact_ScanBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundProofV1
