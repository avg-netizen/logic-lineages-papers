module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniversalBodyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowExternalIDStageProof

public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniversalBodyProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticOperatorsSupportProof OrdinaryArithmetic
open NumberedWindowExternalIDStages ExternalOrdinalInterfaceID1Targets
open Paper16ID1UniversalBodyTargetsV1

theorem exact_PositiveUniversalView : PositiveUniversalView := by
  intro alpha B
  induction B with
  | arithmetic phi =>
    intro P v
    constructor
    · intro h
      exact ⟨(embeddingTruth _ phi P v).mp h, fun _ hFalse => False.elim hFalse⟩
    · intro h
      exact (embeddingTruth _ phi P v).mpr h.1
  | predicate t =>
    intro P v
    constructor
    · intro h
      exact ⟨True.intro, fun _ equal => equal ▸ (predicateTruth P t v).mp h⟩
    · intro h
      exact (predicateTruth P t v).mpr (h.2 (t.realize v) rfl)
  | conj p q ihp ihq =>
    intro P v
    constructor
    · intro h
      have both := (conjTruth P p q v).mp h
      have left := (ihp P v).mp both.1
      have right := (ihq P v).mp both.2
      refine ⟨⟨left.1, right.1⟩, ?_⟩
      intro n child
      rcases child with hp | hq
      · exact left.2 n hp
      · exact right.2 n hq
    · intro h
      exact (conjTruth P p q v).mpr
        ⟨(ihp P v).mpr ⟨h.1.1, fun n hn => h.2 n (Or.inl hn)⟩,
         (ihq P v).mpr ⟨h.1.2, fun n hn => h.2 n (Or.inr hn)⟩⟩
  | guarded g p ih =>
    intro P v
    constructor
    · intro h
      have guarded := (guardedTruth P g p v).mp h
      exact ⟨fun hg => ((ih P v).mp (guarded hg)).1,
        fun n hn => ((ih P v).mp (guarded hn.1)).2 n hn.2⟩
    · intro h
      exact (guardedTruth P g p v).mpr (fun hg =>
        (ih P v).mpr ⟨h.1 hg, fun n hn => h.2 n ⟨hg, hn⟩⟩)
  | all p ih =>
    intro P v
    constructor
    · intro h
      have every := (allTruth P p v).mp h
      refine ⟨fun xs => ((ih P (Sum.elim v xs)).mp (every xs)).1, ?_⟩
      intro n child
      obtain ⟨xs, hx⟩ := child
      exact ((ih P (Sum.elim v xs)).mp (every xs)).2 n hx
    · intro h
      exact (allTruth P p v).mpr (fun xs =>
        (ih P (Sum.elim v xs)).mpr ⟨h.1 xs, fun n hn => h.2 n ⟨xs, hn⟩⟩)

theorem exact_BodyStageUniversalView : BodyStageUniversalView := by
  intro B a n
  rw [NumberedWindowExternalIDStageProof.stageEq (· < ·) Ordinal.lt_wf (bodyOperator B) a]
  change PositiveArithmeticOperators.realize
    (fun m => ∃ b : Ordinal.{0}, ∃ _ : b < a, stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m)
    B.formula ![n] ↔ _
  simpa only [bodyDomain, bodyChild, exists_prop] using
    exact_PositiveUniversalView (Fin 1) B
      (fun m => ∃ b : Ordinal.{0}, ∃ _ : b < a, stage (· < ·) Ordinal.lt_wf (bodyOperator B) b m) ![n]

#print axioms exact_PositiveUniversalView
#print axioms exact_BodyStageUniversalView

end LogicLineages.PersistentMarking.Paper16ID1UniversalBodyProofV1
