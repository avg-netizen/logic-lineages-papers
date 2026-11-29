module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Original arithmetic equality is preserved by the actual raw constructors and both matrix columns.
Frozen target SHA-256 `72f66bc40ac6fd91e5359206f3f973f4cbd9d6fb9098a008b8c0130e24b77b50`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (SparseConsCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1

theorem exact_SparseConsCongruence : SparseConsCongruence := by
  intro B α Γ h i t u head tail
  have mapped := inputsTransport fieldCons (rawCons h t) ![h,t] ![i,u]
    (fun j => Fin.cases head (Fin.cases tail (fun k => Fin.elim0 k)) j)
    (consGraph (body := B) (Γ := Γ) h t)
  exact valueUnique fieldCons (rawCons h t) (rawCons i u) ![i,u] mapped (consGraph i u)

theorem exact_EqualMatrixColumns : EqualMatrixColumns := by
  intro terms bound B α Γ input depth a b x y raw first second
  have tape (i : Fin 3) :
      Nonempty (Derivation B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn
        ((![input,depth,a] : Fin 3 → _) i) ((![input,depth,b] : Fin 3 → _) i))) :=
    Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases raw (fun j => Fin.elim0 j))) i
  cases terms
  · let p := matrixArgumentValue bound
    have moved := inputsTransport p x ![input,depth,a] ![input,depth,b] tape first
    exact valueUnique p x y ![input,depth,b] moved second
  · let p := singletonMatrixValue bound
    have moved := inputsTransport p (suc x) ![input,depth,a] ![input,depth,b] tape first
    obtain ⟨e⟩ := valueUnique p (suc x) (suc y) ![input,depth,b] moved second
    exact ⟨cancelSuc e⟩

#print axioms exact_SparseConsCongruence
#print axioms exact_EqualMatrixColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
