module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof

/-! Frozen target SHA-256 `0d7d6b50653ab3e2a66fef2f704634a871d2ad0df98310747475f4f22693f217`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyCoreFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (valueUnique projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl congSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (markInput labelOutput rootExpected positiveLabel)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (numberedSource)
open Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1 (exact_OpenCopyOwnerList)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairEqual)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem copyCases (xs : Fin 3 → OTerm α) (rows : List (Nat × Nat)) (goal : Formula α) :
    ∀ Γ : List (Formula α), D B Γ (bit (copyReplayRows rows) xs) →
    (∀ f g : Nat, (f,g) ∈ rows → ∀ Δ : List (Formula α),
      (∀ p ∈ Γ, p ∈ Δ) → D B Δ (bit (copyReplayRow f g) xs) → D B Δ goal) →
    D B Γ goal := by
  induction rows with
  | nil =>
    intro Γ held use
    have bad := valueUnique (constantZero 3) (suc z) z xs held (constantZeroValue xs)
    exact bad.map (fun impossible => Derivation.explosion (sucNeZeroApply impossible))
  | cons p remaining ih =>
    obtain ⟨f,g⟩ := p
    intro Γ checked use
    let row := copyReplayRow f g
    let G := bit row xs
    apply stationaryCases ⟨excludedMiddle G⟩
    · exact use f g List.mem_cons_self (G :: Γ) (fun p mem => List.mem_cons_of_mem _ mem)
        ⟨.hypothesis List.mem_cons_self⟩
    · have failure : D B (G.not :: Γ) G.not := ⟨.hypothesis List.mem_cons_self⟩
      have later := zeroBranchElim (normalize row) (copyReplayRows remaining) (literal 3 1)
        (suc z) xs (normalizeReject row xs failure) (withHyp checked G.not)
      apply ih (G.not :: Γ) later
      intro left right mem Δ keep active
      exact use left right (List.mem_cons_of_mem _ mem) Δ
        (fun p hp => keep p (List.mem_cons_of_mem _ hp)) active

private theorem moveCons (a b c d : OTerm α) (head : D B Γ (eqn a c)) (tail : D B Γ (eqn b d)) :
    D B Γ (eqn (rawCons a b) (rawCons c d)) :=
  (exchangeImagePairEqual a b c d head tail).map congSuc

private theorem moveLabel (f t g u label bs es : OTerm α)
    (head : D B Γ (eqn f g)) (type : D B Γ (eqn t u)) :
    D B Γ (eqn (labelOutput f t label bs es) (labelOutput g u label bs es)) := by
  let rest := rawCons label (rawCons bs (rawCons es z))
  exact moveCons (numeral 5) (rawCons f (rawCons t rest)) (numeral 5) (rawCons g (rawCons u rest))
    ⟨refl _⟩ (moveCons f (rawCons t rest) g (rawCons u rest) head (moveCons t rest u rest type ⟨refl _⟩))

private theorem moveOwnerList (f f' k bs es : OTerm α) (domains : List Nat) (same : D B Γ (eqn f f')) :
    D B Γ (eqn (copyOwnerListTerm f k bs es domains) (copyOwnerListTerm f' k bs es domains)) := by
  induction domains with
  | nil => exact ⟨refl _⟩
  | cons dom tail ih =>
    let ty : OTerm α := numeral dom
    exact moveCons (labelOutput f ty k bs es) (copyOwnerListTerm f k bs es tail)
      (labelOutput f' ty k bs es) (copyOwnerListTerm f' k bs es tail)
      (moveLabel f ty f' ty k bs es same ⟨refl _⟩) ih

private theorem moveMark (g bs es : OTerm α) (same : D B Γ (eqn bs es)) :
    D B Γ (eqn (markInput g bs) (markInput g es)) :=
  moveCons (numeral 4) (rawCons g (rawCons bs z)) (numeral 4) (rawCons g (rawCons es z)) ⟨refl _⟩
    (moveCons g (rawCons bs z) g (rawCons es z) ⟨refl _⟩ (moveCons bs z es z same ⟨refl _⟩))

private theorem readFieldEq (p : Program 3) (value : Nat) (x : OTerm α) (xs : Fin 3 → OTerm α)
    (observed : D B Γ (programGraph p x xs))
    (checked : D B Γ (bit (.composition equalityTest ![p,literal 3 value]) xs)) :
    D B Γ (eqn x (numeral value)) := by
  apply equalityOfAcceptance
  apply compositionRecover equalityTest ![p,literal 3 value] (suc z) xs ![x,numeral value] checked
  intro i
  exact Fin.cases observed (Fin.cases (literalGraph value xs) (fun k => Fin.elim0 k)) i

private theorem chosenFields (f g : Nat) (head ty k bs es payload r : OTerm α)
    (row : D B Γ (bit (copyReplayRow f g) ![labelOutput head ty (suc k) bs es,payload,r])) :
    D B Γ (eqn (labelOutput head ty (suc k) bs es)
      (labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es)) ∧
    D B Γ (eqn r (markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2))) := by
  let q := labelOutput head ty (suc k) bs es
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let h : Program 3 := .composition equalityTest ![frameSlot 0 0,literal 3 f]
  let t : Program 3 := .composition equalityTest ![frameSlot 1 0,literal 3 (declaration g).1]
  let out := copyExpected g
  let H := rootExpected out
  let domains := (declaration g).2
  let ng : OTerm α := numeral g
  let args := copyOwnerListTerm head k bs es domains
  let generated := markInput ng args
  have parts := conjunctionRecover h (conjunction t H) xs row
  have right := conjunctionRecover t H xs (parts.map Derivation.conjunctionRight)
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [head,ty,suc k,bs,es] (literalGraph 5 ![q])).2
  have atHead := readFieldEq (frameSlot 0 0) f head xs (onTape _ 0 head xs fields.1)
    (parts.map Derivation.conjunctionLeft)
  have atType := readFieldEq (frameSlot 1 0) (declaration g).1 ty xs (onTape _ 0 ty xs fields.2.1)
    (right.map Derivation.conjunctionLeft)
  have argsReady := exact_OpenCopyOwnerList B α Γ head ty k bs es payload r domains
  have rest := consOfGraph (copyOwnerList domains) (constantZero 3) args z xs argsReady (constantZeroValue xs)
  have after := consOfGraph (literal 3 g) _ ng _ xs (literalGraph g xs) rest
  have emitted : D B Γ (programGraph out generated xs) :=
    consOfGraph (literal 3 4) _ (numeral 4) _ xs (literalGraph 4 xs) after
  have target : D B Γ (eqn generated r) := by
    apply equalityOfAcceptance
    apply compositionRecover equalityTest ![out,.projection 2] (suc z) xs ![generated,r]
      (right.map Derivation.conjunctionRight)
    intro i
    exact Fin.cases emitted (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) i
  have moved := moveMark ng args (copyOwnerListTerm (numeral f) k bs es domains)
    (moveOwnerList head (numeral f) k bs es domains atHead)
  obtain ⟨e⟩ := target
  exact ⟨moveLabel head ty (numeral f) (numeral (declaration g).1) (suc k) bs es atHead atType,
    moved.map (ID1Completion.InternalTagArithmeticSupportProof.trans
      (ID1Completion.InternalTagArithmeticSupportProof.symm e))⟩

theorem exact_OpenTransparentCopyCoreFields : OpenTransparentCopyCoreFields := by
  intro S K V B α Γ head ty k bs es payload r goal q held use
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let rows := copyReplayPairs S K
  let check := copyReplayRows rows
  have a := conjunctionRecover (onRaw V 0)
    (conjunction (onRaw V 2) (conjunction numberedSource (conjunction positiveLabel check))) xs held
  have b := conjunctionRecover (onRaw V 2) (conjunction numberedSource (conjunction positiveLabel check))
    xs (a.map Derivation.conjunctionRight)
  have c := conjunctionRecover numberedSource (conjunction positiveLabel check)
    xs (b.map Derivation.conjunctionRight)
  have d := conjunctionRecover positiveLabel check xs (c.map Derivation.conjunctionRight)
  apply copyCases xs rows goal Γ (d.map Derivation.conjunctionRight)
  intro f g listed Δ keep row
  obtain ⟨source,target⟩ := chosenFields f g head ty k bs es payload r row
  exact use f g listed Δ keep source target

#print axioms exact_OpenTransparentCopyCoreFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyCoreFieldsProofV1
