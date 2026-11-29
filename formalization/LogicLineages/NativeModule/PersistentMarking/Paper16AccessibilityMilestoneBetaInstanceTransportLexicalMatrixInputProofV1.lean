module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionSyntaxProof (belowInstantiate)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (lexicalMatrixBelow lexicalMatrixPredicate)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1 (lexicalMatrixAtRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalResultRetape)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalMatrixInputRetape : OpenLexicalMatrixInputRetape := by
  intro s F Decl DA R TV HV C G column B α Γ old raw input depth src ty out P equal earlier typed observed
  let φ : Formula (α ⊕ Fin 1) :=
    below (lift (lexicalMatrixPredicate s F Decl DA R TV HV C G)) (.var (.inr 0))
  have motive (q) : instantiate φ (emb q) = lexicalMatrixBelow s F Decl DA R TV HV C G q :=
    belowInstantiate (lexicalMatrixPredicate s F Decl DA R TV HV C G) q
  obtain ⟨oldRank⟩ := earlier
  have fromOld : Derivation B Γ (instantiate φ (emb old)) := by rwa [motive]
  have intoNew := equal.map (fun e => Derivation.equalityElimination φ (emb old) (emb raw) e fromOld)
  have rank : Nonempty (Derivation B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw)) :=
    by simpa only [motive] using intoNew
  refine ⟨rank,exact_OpenLexicalResultRetape P B α Γ src old raw ty equal typed,?_⟩
  have inputs : ∀ i : Fin 3, Nonempty (Derivation B Γ
      (ID1Completion.InternalTagArithmeticSyntaxProof.eqn
        ((![input,depth,old] : Fin 3 → _) i) ((![input,depth,raw] : Fin 3 → _) i))) := by
    intro i
    exact Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases equal (fun k => Fin.elim0 k))) i
  cases column
  · exact inputsTransport (matrixArgumentValue G) out ![input,depth,old] ![input,depth,raw] inputs observed
  · exact inputsTransport (singletonMatrixValue G) (suc out) ![input,depth,old] ![input,depth,raw] inputs observed

theorem exact_OpenLexicalObservedType : OpenLexicalObservedType := by
  intro P B α Γ ctx raw observed expected typed literal
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
    ctx raw observed _ typed
  intro β j Δ _ _ keep data
  have known := renameInto literal j Δ keep
  simp only [unaryRename] at known
  rw [eqnRelabel]
  exact valueUnique P.annotation (observed.relabel j) (expected.relabel j) ![raw.relabel j] data.2.2.1 known

#print axioms exact_OpenLexicalMatrixInputRetape
#print axioms exact_OpenLexicalObservedType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1
