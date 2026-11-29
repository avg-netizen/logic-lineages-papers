module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRetapeTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRetapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename consTermRename)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalControlGraphSupportProof (programRename emptyRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding varBind liftBind sucSubst sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRetapeTargetsV1

attribute [local irreducible] programGraph

private theorem impRename {α β : Type} (A C : Formula α) (j : α → β) :
    (A.imp C).relabel j = (A.relabel j).imp (C.relabel j) := rfl

theorem cancellationTermRename {α β : Type} (H : Program 2)
    (raw arg amount cutoff raised expected : OTerm α) (j : α → β) :
    (cancellationTerm H raw arg amount cutoff raised expected).relabel j =
    cancellationTerm H (raw.relabel j) (arg.relabel j) (amount.relabel j) (cutoff.relabel j)
      (raised.relabel j) (expected.relabel j) := by
  simp only [cancellationTerm,impRename,conjunctionRename,graph3,programRename,
    consTermRename,emptyRename,sucRelabel,addRelabel]

theorem cancellationArgsRename {α β : Type} (H : Program 2)
    (raw arg amount cutoff raised expected : OTerm α) (j : α → β) :
    (cancellationArgs H raw arg amount cutoff raised expected).relabel j =
    cancellationArgs H (raw.relabel j) (arg.relabel j) (amount.relabel j) (cutoff.relabel j)
      (raised.relabel j) (expected.relabel j) := by
  simp only [cancellationArgs,impRename,conjunctionRename,graph3,programRename,
    consTermRename,emptyRename,sucRelabel,addRelabel]

private theorem termBind {α : Type} (H : Program 2) (raw arg amount cutoff raised expected : OTerm α) :
    instantiate (cancellationTerm H (.var (.inr 0)) (arg.relabel Sum.inl)
      (amount.relabel Sum.inl) (cutoff.relabel Sum.inl) (raised.relabel Sum.inl) (expected.relabel Sum.inl))
      (emb raw) =
    cancellationTerm H raw arg amount cutoff raised expected := by
  rw [instantiate,bindEmbedding]
  simp only [cancellationTerm,impSubst,conjunctionSubst,graph3,programSubst,
    consTermSubst,emptySubst,sucSubst,addSubst,varBind,liftBind]

private theorem argsBind {α : Type} (H : Program 2) (raw arg amount cutoff raised expected : OTerm α) :
    instantiate (cancellationArgs H (.var (.inr 0)) (arg.relabel Sum.inl)
      (amount.relabel Sum.inl) (cutoff.relabel Sum.inl) (raised.relabel Sum.inl) (expected.relabel Sum.inl))
      (emb raw) =
    cancellationArgs H raw arg amount cutoff raised expected := by
  rw [instantiate,bindEmbedding]
  simp only [cancellationArgs,impSubst,conjunctionSubst,graph3,programSubst,
    consTermSubst,emptySubst,sucSubst,addSubst,varBind,liftBind]

theorem exact_MatrixCancellationRetape : MatrixCancellationRetape := by
  intro H B α Γ raw shape arg amount cutoff raised expected equal
  obtain ⟨same⟩ := equal
  constructor
  · rintro ⟨earlier⟩
    let theta := below (lift (cancellationPredicate H (α := α))) (.var (.inr 0))
    have moved := Derivation.equalityElimination theta (emb raw) (emb shape) same
    dsimp only [theta] at moved
    rw [belowInstantiate,belowInstantiate] at moved
    exact ⟨moved earlier⟩
  constructor
  · rintro ⟨atShape⟩
    let theta : Formula (α ⊕ Fin 1) := cancellationTerm H (.var (.inr 0)) (arg.relabel Sum.inl)
      (amount.relabel Sum.inl) (cutoff.relabel Sum.inl) (raised.relabel Sum.inl) (expected.relabel Sum.inl)
    have moved := Derivation.equalityElimination theta (emb shape) (emb raw) (symm same)
    dsimp only [theta] at moved
    rw [termBind,termBind] at moved
    exact ⟨moved atShape⟩
  · rintro ⟨atShape⟩
    let theta : Formula (α ⊕ Fin 1) := cancellationArgs H (.var (.inr 0)) (arg.relabel Sum.inl)
      (amount.relabel Sum.inl) (cutoff.relabel Sum.inl) (raised.relabel Sum.inl) (expected.relabel Sum.inl)
    have moved := Derivation.equalityElimination theta (emb shape) (emb raw) (symm same)
    dsimp only [theta] at moved
    rw [argsBind,argsBind] at moved
    exact ⟨moved atShape⟩

#print axioms exact_MatrixCancellationRetape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRetapeProofV1
