module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreEnvelopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename valueUnique equalEqn)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl zeroNeSuc)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreEnvelopeProof (exact_OpenDCore)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundProofV1 (exact_ScanBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2 (exact_MultisetEarlierFromBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
  (canonicalBaseStep baseStep scratchSame scratchEmpty)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayProofV1 (exact_OpenDirectReplay)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1 (OpenPositiveImplication)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem acceptanceRename (p : Program 2) (y x : OTerm α) (j : α → β) :
    (Accepted p y x).relabel j = Accepted p (y.relabel j) (x.relabel j) := by
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]

private theorem replaceWitness (p : Program 3) (s w t v : OTerm α)
    (same : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn w v))
    (held : D B Γ (programGraph p (suc z) ![s,w,t])) :
    D B Γ (programGraph p (suc z) ![s,v,t]) := by
  unfold programGraph at held ⊢
  apply graphInputTransport B α 3 Γ _ (suc z) ![s,w,t] ![s,v,t] _ held
  intro k
  rw [onEquality]
  exact Fin.cases ⟨refl s⟩ (Fin.cases same (Fin.cases ⟨refl t⟩ (fun i => Fin.elim0 i))) k

private theorem noZero (p : Program 3) (i : Program 1) (count : Program 2)
    (s t : OTerm α) (held : D B Γ (programGraph (dCore i p count) (suc z) ![s,z,t])) :
    D B Γ (⊥ : Formula α) := by
  apply exact_OpenDCore i p count B α Γ s z t (⊥ : Formula α) held
  intro β j Δ a b c _ _ report _
  rw [equalEqn,zRelabel] at report
  obtain ⟨eq⟩ := report
  exact ⟨zeroNeSuc eq⟩

private theorem chosenFromScan (d : Program 3) (bag : Program 1) (fuel : Program 2)
    (y x s t amount out witness : OTerm α)
    (src : D B Γ (unary bag s x)) (dst : D B Γ (unary bag t y))
    (paid : D B Γ (programGraph fuel amount ![y,x]))
    (outcome : D B Γ (programGraph (scanWitness d) out ![amount,s,t]))
    (drop : D B Γ (programGraph predecessor witness ![out])) :
    D B Γ (programGraph (chosenWitness d bag fuel) witness ![y,x]) := by
  let xs : Fin 2 → OTerm α := ![y,x]
  let run : Program 2 := .composition (scanWitness d) ![fuel,atEndpoint bag 1,atEndpoint bag 0]
  have selected : D B Γ (programGraph run out xs) := by
    apply compositionValue (scanWitness d) ![fuel,atEndpoint bag 1,atEndpoint bag 0]
      out xs ![amount,s,t] outcome
    intro k
    exact Fin.cases paid (Fin.cases (atEndpointValue bag 1 xs s src)
      (Fin.cases (atEndpointValue bag 0 xs t dst) (fun i => Fin.elim0 i))) k
  change D B Γ (programGraph (.composition predecessor ![run]) witness xs)
  apply compositionValue predecessor ![run] witness xs ![out] drop
  intro k
  obtain rfl := Fin.eq_zero k
  exact selected

private theorem withBudget (p q : Program 3) (i : Program 1) (count fuel : Program 2) (bag : Program 1)
    (replay : OpenPositiveImplication p q) (y x s t amount got : OTerm α)
    (src : D B Γ (unary bag s x)) (dst : D B Γ (unary bag t y))
    (paid : D B Γ (programGraph fuel amount ![y,x]))
    (chosen : D B Γ (programGraph (chosenWitness (dCore i p count) bag fuel) got ![y,x]))
    (older : D B Γ (programGraph (dCore i p count) (suc z) ![s,got,t])) :
    D B Γ (Accepted (multisetEarlier (dCore i q count) bag fuel) y x) := by
  let d := dCore i p count
  apply optionGraphCases (scanWitness d) ![amount,s,t] (Accepted (multisetEarlier (dCore i q count) bag fuel) y x)
  · intro β j Δ keep empty
    rw [acceptanceRename]
    rw [tripleInputsRename] at empty
    let Y := y.relabel j
    let X := x.relabel j
    let S := s.relabel j
    let T := t.relabel j
    let N := amount.relabel j
    let W := got.relabel j
    have hf := renameInto paid j Δ keep
    simp only [programRename,binaryInputsRename] at hf
    have original := renameInto chosen j Δ keep
    simp only [programRename,binaryInputsRename] at original
    have falseCert := renameInto older j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at falseCert
    have fresh := chosenFromScan d bag fuel Y X S T N z z
      (moveReport j Δ keep bag s x src) (moveReport j Δ keep bag t y dst) hf empty predecessorZero
    have bad := valueUnique (chosenWitness d bag fuel) W z ![Y,X] original fresh
    obtain ⟨impossible⟩ := noZero p i count S T (replaceWitness d S W T z bad falseCert)
    exact ⟨Derivation.explosion impossible⟩
  · intro β j Δ witness keep selected
    rw [acceptanceRename]
    rw [tripleInputsRename] at selected
    let Y := y.relabel j
    let X := x.relabel j
    let S := s.relabel j
    let T := t.relabel j
    let N := amount.relabel j
    let W := got.relabel j
    have a := moveReport j Δ keep bag s x src
    have b := moveReport j Δ keep bag t y dst
    have hf := renameInto paid j Δ keep
    simp only [programRename,binaryInputsRename] at hf
    have original := renameInto chosen j Δ keep
    simp only [programRename,binaryInputsRename] at original
    have last := renameInto older j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at last
    have fresh := chosenFromScan d bag fuel Y X S T N (suc witness) witness a b hf selected
      (predecessorSuccessor witness)
    have e := valueUnique (chosenWitness d bag fuel) W witness ![Y,X] original fresh
    have checked := exact_OpenDirectReplay p q i count replay B β Δ S witness T
      (replaceWitness d S W T witness e last)
    exact exact_MultisetEarlierFromBound (dCore i q count) bag fuel B β Δ Y X T S N witness b a hf
      checked (exact_ScanBound d B β Δ N S T witness selected)

theorem exact_OpenMultisetEarlierReplay : OpenMultisetEarlierReplay := by
  intro p q i count fuel bag replay B α Γ y x held
  let d := dCore i p count
  let xs : Fin 2 → OTerm α := ![y,x]
  let ps : Fin 3 → Program 2 := ![atEndpoint bag 1, chosenWitness d bag fuel, atEndpoint bag 0]
  let Q := multisetEarlier (dCore i q count) bag fuel
  apply programCompositionCases d ps (suc z) xs (Accepted Q y x) held
  intro β j ys Δ keep run values
  rw [acceptanceRename]
  let Y := y.relabel j
  let X := x.relabel j
  let S := ys 0
  let W := ys 1
  let T := ys 2
  have src := values 0
  have chosen := values 1
  have dst := values 2
  simp only [xs,binaryInputsRename] at src chosen dst
  have old : D B Δ (unary bag S X) := atEndpointRecover bag 1 ![Y,X] S src
  have new : D B Δ (unary bag T Y) := atEndpointRecover bag 0 ![Y,X] T dst
  have same : ys = ![S,W,T] := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) k
  rw [same,sucRelabel,zRelabel] at run
  apply programCases fuel ![Y,X] (Accepted Q Y X)
  intro γ k Θ amount retain paid
  rw [acceptanceRename]
  rw [binaryInputsRename] at paid
  have ch := renameInto chosen k Θ retain
  simp only [programRename,binaryInputsRename] at ch
  have cert := renameInto run k Θ retain
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at cert
  exact withBudget p q i count fuel bag replay (Y.relabel k) (X.relabel k)
    (S.relabel k) (T.relabel k) amount (W.relabel k)
    (moveReport k Θ retain bag S X old) (moveReport k Θ retain bag T Y new) paid ch cert

theorem exact_OpenCanonicalBaseReplay : OpenCanonicalBaseReplay := by
  intro old new i count fuel slot types Q replay B α Γ y x received
  let xs : Fin 2 → OTerm α := ![y,x]
  let tail := conjunction (atEndpoint constructorHead 0)
    (either (scratchSame i slot types true) (scratchEmpty i slot types true))
  have all := conjunctionRecover (baseStep (dCore i old count) Q fuel) tail xs received
  have source := conjunctionRecover (rankSame Q) (multisetEarlier (dCore i old count) Q.base fuel) xs
    (andL all)
  have reduced := exact_OpenMultisetEarlierReplay old new i count fuel Q.base replay B α Γ y x (andR source)
  have base := conjunctionAccept (rankSame Q) (multisetEarlier (dCore i new count) Q.base fuel) xs
    (andL source) reduced
  exact conjunctionAccept (baseStep (dCore i new count) Q fuel) tail xs base (andR all)

#print axioms exact_OpenMultisetEarlierReplay
#print axioms exact_OpenCanonicalBaseReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayProofV1
