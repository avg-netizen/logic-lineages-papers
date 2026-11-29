module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunShapeMotiveProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Transport actual physical input and result records using original-calculus equality. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc sucRelabel z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (graph3Rename)
open NumberedWindowInternalSparseRawRunShapeMotiveProof (pairRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1 (exact_ExchangeDisjunctionMap)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exchangeImageGraphRename {β : Type} (X : Program 2) (x y out : OTerm α) (j : α → β) :
    (programGraph X out ![x,y]).relabel j =
      programGraph X (out.relabel j) ![x.relabel j,y.relabel j] := by
  rw [programRename, pairRename]

theorem exchangeImageUnaryRename {β : Type} (S : Program 1) (x out : OTerm α) (j : α → β) :
    (unary S out x).relabel j = unary S (out.relabel j) (x.relabel j) := by
  have tape : (fun i : Fin 1 => ((![x] : Fin 1 → OTerm α) i).relabel j) = ![x.relabel j] := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  unfold unary
  rw [programRename, tape]

theorem exchangeImageResultRename {β : Type} (X : Program 2) (x y : OTerm α) (j : α → β) :
    (rawExchangeImage X x y).relabel j = rawExchangeImage X (x.relabel j) (y.relabel j) := by
  change ((eqn x y).relabel j) ⊔ ((programGraph X (suc z) ![x,y]).relabel j) = _
  rw [eqnRelabel, exchangeImageGraphRename, sucRelabel, zRelabel]
  rfl

theorem exchangeImageFork {β : Type} (j : α → β) (Δ : List (Formula β))
    (retain : ∀ p ∈ Γ, p.relabel j ∈ Δ) {p : Formula α} (held : D B Γ p) :
    D B Δ (p.relabel j) :=
  renameInto held j Δ retain

theorem exchangeImageKeep (Δ : List (Formula α)) (retain : ∀ p ∈ Γ, p ∈ Δ)
    {p : Formula α} (held : D B Γ p) : D B Δ p :=
  held.map (Derivation.weakening retain)

theorem exchangeImageUnaryTape (S : Program 1) (old new out : OTerm α)
    (same : D B Γ (eqn old new)) (held : D B Γ (unary S out old)) :
    D B Γ (unary S out new) :=
  inputsTransport S out ![old] ![new] (fun i => Fin.cases same (fun j => Fin.elim0 j) i) held

theorem exchangeImagePairTape (X : Program 2) (a b q r out : OTerm α)
    (left : D B Γ (eqn a q)) (right : D B Γ (eqn b r))
    (held : G B Γ X out ![a,b]) : G B Γ X out ![q,r] :=
  inputsTransport X out ![a,b] ![q,r] (fun i => Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i) held

theorem exchangeImagePairEqual (a b q r : OTerm α)
    (left : D B Γ (eqn a q)) (right : D B Γ (eqn b r)) :
    D B Γ (eqn (pairTerm a b) (pairTerm q r)) := by
  have moved := exchangeImagePairTape pair a b q r (pairTerm a b) left right (pairGraph a b)
  exact valueUnique pair (pairTerm a b) (pairTerm q r) ![q,r] moved (pairGraph q r)

theorem exchangeImageColumnTape (terms : Bool) (bound : Program 3) (input depth old new out : OTerm α)
    (same : D B Γ (eqn old new)) (held : D B Γ (matrixColumnReport terms bound input depth old out)) :
    D B Γ (matrixColumnReport terms bound input depth new out) := by
  have tape (i : Fin 3) :
      D B Γ (eqn ((![input,depth,old] : Fin 3 → OTerm α) i) ((![input,depth,new] : Fin 3 → OTerm α) i)) :=
    Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases same (fun j => Fin.elim0 j))) i
  cases terms
  · exact inputsTransport (matrixArgumentValue bound) out ![input,depth,old] ![input,depth,new] tape held
  · exact inputsTransport (singletonMatrixValue bound) (suc out) ![input,depth,old] ![input,depth,new] tape held

theorem exchangeImageResultTape (X : Program 2) (x y l r : OTerm α)
    (left : D B Γ (eqn x l)) (right : D B Γ (eqn y r)) (known : D B Γ (rawExchangeImage X x y)) :
    D B Γ (rawExchangeImage X l r) := by
  let p := eqn x y
  let q := programGraph X (suc z) ![x,y]
  apply exact_ExchangeDisjunctionMap B α Γ p q (eqn l r) (programGraph X (suc z) ![l,r]) _ _ known
  · obtain ⟨le⟩ := exchangeImageKeep (p :: Γ) (fun _ h => List.mem_cons_of_mem _ h) left
    obtain ⟨re⟩ := exchangeImageKeep (p :: Γ) (fun _ h => List.mem_cons_of_mem _ h) right
    exact ⟨trans (symm le) (trans (.hypothesis List.mem_cons_self) re)⟩
  · exact exchangeImagePairTape X x y l r (suc z)
      (exchangeImageKeep (q :: Γ) (fun _ h => List.mem_cons_of_mem _ h) left)
      (exchangeImageKeep (q :: Γ) (fun _ h => List.mem_cons_of_mem _ h) right)
      ⟨.hypothesis List.mem_cons_self⟩

theorem exact_ExchangeImageResult (X : Program 2) (terms : Bool) (bound : Program 3)
    (input depth a b x y l r : OTerm α)
    (left : D B Γ (matrixColumnReport terms bound input depth a x))
    (right : D B Γ (matrixColumnReport terms bound input depth b y))
    (observedLeft : D B Γ (matrixColumnReport terms bound input depth a l))
    (observedRight : D B Γ (matrixColumnReport terms bound input depth b r))
    (known : D B Γ (rawExchangeImage X x y)) : D B Γ (rawExchangeImage X l r) := by
  have le := exact_EqualMatrixColumns terms bound B α Γ input depth a a x l ⟨refl a⟩ left observedLeft
  have re := exact_EqualMatrixColumns terms bound B α Γ input depth b b y r ⟨refl b⟩ right observedRight
  exact exchangeImageResultTape X x y l r le re known

#print axioms exchangeImagePairEqual
#print axioms exact_ExchangeImageResult

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
