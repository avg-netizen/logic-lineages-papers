module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Preserve the actual smaller exchange row through the literal cons matrix step.
Frozen target SHA-256 `2f6d632f23e995493861a79bf382d58b077790d44d5358dc813b016f125e26fd`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds exact_OpenSparsePairStrict)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
  (exact_SparseConsCongruence exact_EqualMatrixColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1 (exchangeListAlternatives)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1 (exact_OpenExchangeConsParts)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionRight exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeConsImageTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem onHead (H : Program 2) (Dec : Program 1) (Bag : Program 2) (a b t u : OTerm α)
    (same : D B Γ (eqn t u))
    (changed : D B Γ (rawExchangeImage (exchangeProjection true H Dec Bag) a b)) :
    D B Γ (rawExchangeImage (exchangeProjection false H Dec Bag) (rawCons a t) (rawCons b u)) := by
  let head := programGraph (exchangeProjection true H Dec Bag) (suc z) ![a,b]
  let tail := programGraph (exchangeProjection false H Dec Bag) (suc z) ![t,u]
  let lhs := rawCons a t
  let rhs := rawCons b u
  apply exact_ExchangeDisjunctionMap B α Γ (eqn a b) head (eqn lhs rhs)
    (programGraph (exchangeProjection false H Dec Bag) (suc z) ![lhs,rhs]) _ _ changed
  · exact exact_SparseConsCongruence B α _ a b t u ⟨.hypothesis List.mem_cons_self⟩
      (same.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h)))
  · let Δ := head :: Γ
    have keep : D B Δ (eqn t u) := same.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h))
    obtain ⟨e⟩ := keep
    exact (exact_OpenExchangeConsParts H Dec Bag B α Δ a b t u).mpr
      (exact_ExchangeDisjunctionLeft B α Δ _ (eqn a b ⊓ tail)
        ⟨.conjunctionIntroduction (.hypothesis List.mem_cons_self) e⟩)

private theorem onTail (H : Program 2) (Dec : Program 1) (Bag : Program 2) (a b t u : OTerm α)
    (same : D B Γ (eqn a b))
    (changed : D B Γ (rawExchangeImage (exchangeProjection false H Dec Bag) t u)) :
    D B Γ (rawExchangeImage (exchangeProjection false H Dec Bag) (rawCons a t) (rawCons b u)) := by
  let head := programGraph (exchangeProjection true H Dec Bag) (suc z) ![a,b]
  let tail := programGraph (exchangeProjection false H Dec Bag) (suc z) ![t,u]
  let lhs := rawCons a t
  let rhs := rawCons b u
  apply exact_ExchangeDisjunctionMap B α Γ (eqn t u) tail (eqn lhs rhs)
    (programGraph (exchangeProjection false H Dec Bag) (suc z) ![lhs,rhs]) _ _ changed
  · exact exact_SparseConsCongruence B α _ a b t u
      (same.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h))) ⟨.hypothesis List.mem_cons_self⟩
  · let Δ := tail :: Γ
    have keep : D B Δ (eqn a b) := same.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h))
    obtain ⟨e⟩ := keep
    exact (exact_OpenExchangeConsParts H Dec Bag B α Δ a b t u).mpr
      (exact_ExchangeDisjunctionRight B α Δ (head ⊓ eqn t u) _
        ⟨.conjunctionIntroduction e (.hypothesis List.mem_cons_self)⟩)

theorem exact_OpenExchangeConsImage : OpenExchangeConsImage := by
  intro H Dec Bag bound B α Γ input depth a b t u a' b' t' u' X Y left right
    exchange sa sb st su earlier
  refine ⟨exact_MatrixProjectedCons bound B α Γ input depth a t a' t' sa st,
    exact_MatrixProjectedCons bound B α Γ input depth b u b' u' sb su,?_⟩
  let HP := programGraph X (suc z) ![a,b] ⊓ eqn t u
  let TP := eqn a b ⊓ programGraph Y (suc z) ![t,u]
  let goal := rawExchangeImage Y (rawCons a' t') (rawCons b' u')
  obtain ⟨orderedA,orderedT⟩ := exact_OpenRawConsBounds B α Γ a t
  obtain ⟨orderedB,orderedU⟩ := exact_OpenRawConsBounds B α Γ b u
  have lowerHead := exact_OpenSparsePairStrict B α Γ a b left right orderedA orderedB
  have lowerTail := exact_OpenSparsePairStrict B α Γ t u left right orderedT orderedU
  have ifHead : D B (HP :: Γ) goal := by
    let Δ := HP :: Γ
    have move {p : Formula α} (h : D B Γ p) : D B Δ p :=
      h.map (Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q))
    have source : Derivation B Δ HP := .hypothesis List.mem_cons_self
    have keepTail := exact_EqualMatrixColumns false bound B α Δ input depth t u t' u'
      ⟨.conjunctionRight source⟩ (move st) (move su)
    have changeHead := earlier true Δ a b a' b' (fun _ h => List.mem_cons_of_mem _ h)
      (move lowerHead) ⟨.conjunctionLeft source⟩ (move sa) (move sb)
    exact onHead H Dec Bag a' b' t' u' keepTail changeHead
  have ifTail : D B (TP :: Γ) goal := by
    let Δ := TP :: Γ
    have move {p : Formula α} (h : D B Γ p) : D B Δ p :=
      h.map (Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q))
    have source : Derivation B Δ TP := .hypothesis List.mem_cons_self
    have keepHead := exact_EqualMatrixColumns true bound B α Δ input depth a b a' b'
      ⟨.conjunctionLeft source⟩ (move sa) (move sb)
    have changeTail := earlier false Δ t u t' u' (fun _ h => List.mem_cons_of_mem _ h)
      (move lowerTail) ⟨.conjunctionRight source⟩ (move st) (move su)
    exact onTail H Dec Bag a' b' t' u' keepHead changeTail
  obtain ⟨cases⟩ := (exact_OpenExchangeConsParts H Dec Bag B α Γ a b t u).mp exchange
  obtain ⟨h⟩ := ifHead
  obtain ⟨t⟩ := ifTail
  exact ⟨disjunctionElimination cases (.implicationIntroduction h) (.implicationIntroduction t)⟩

#print axioms exact_OpenExchangeConsImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConsImageProofV1
