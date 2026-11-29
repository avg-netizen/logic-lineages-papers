module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover conjunctionAccept constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique outputTransport)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf equalityGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def zeroTape : Fin 3 → Program 1 := ![constantZero 1,constantZero 1,.projection 0]

private theorem zeroReads (raw : OTerm α) :
    ∀ i : Fin 3, D B Γ (programGraph (zeroTape i) (![z,z,raw] i) ![raw]) :=
  fun i => Fin.cases (constantZeroValue ![raw]) (Fin.cases (constantZeroValue ![raw])
    (Fin.cases (projectionValue 0 ![raw]) (fun k => Fin.elim0 k))) i

private theorem recoverCheck (raw : OTerm α)
    (checked : D B Γ (unary zeroShiftTest (suc z) raw)) :
    D B Γ (zeroShiftRaw raw) := by
  apply programCompositionCases equalityTest ![zeroShiftTerm,.succ] (suc z) ![raw]
    (zeroShiftRaw raw) checked
  intro β j ys Δ _ compared children
  rw [inputsRename] at children
  simp only [sucRelabel,zRelabel] at compared
  let q := raw.relabel j
  have tape : ys = Fin.cons (ys 0) (Fin.cons (ys 1) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  have accepted : D B Δ (equalityGraph (suc z) (ys 0) (ys 1)) := by
    change D B Δ (programGraph equalityTest (suc z) (Fin.cons (ys 0) (Fin.cons (ys 1) Fin.elim0)))
    rw [← tape]
    exact compared
  have arithmetic := equalityOfAcceptance (ys 0) (ys 1) accepted
  have successor := valueUnique (.succ : Program 1) (ys 1) (suc q) ![q]
    (children 1) (successorValue ![q])
  obtain ⟨e⟩ := arithmetic
  obtain ⟨f⟩ := successor
  have got := compositionRecover matrixShiftValue zeroTape (ys 0) ![q] ![z,z,q]
    (children 0) (zeroReads q)
  simp only [zeroShiftRaw,graph3Rename,sucRelabel,zRelabel]
  exact outputTransport matrixShiftValue (ys 0) (suc q) ![z,z,q] ⟨trans e f⟩ got

private theorem checkIntro (raw : OTerm α) (known : D B Γ (zeroShiftRaw raw)) :
    D B Γ (unary zeroShiftTest (suc z) raw) := by
  let q := suc raw
  have h : D B Γ (unary zeroShiftTerm q raw) :=
    compositionValue matrixShiftValue zeroTape q ![raw] ![z,z,raw] known (zeroReads raw)
  apply compositionValue equalityTest ![zeroShiftTerm,.succ] (suc z) ![raw] ![q,q]
    (equalitySelf q)
  intro i
  exact Fin.cases h (Fin.cases (successorValue ![raw]) (fun k => Fin.elim0 k)) i

theorem exact_OpenZeroShiftGuard : OpenZeroShiftGuard := by
  intro V B α Γ raw
  constructor
  · intro yes
    have parts := conjunctionRecover V zeroShiftTest ![raw] yes
    exact andIntro (andLeft parts) (recoverCheck raw (andRight parts))
  · intro parts
    exact conjunctionAccept V zeroShiftTest ![raw] (andLeft parts) (checkIntro raw (andRight parts))

#print axioms exact_OpenZeroShiftGuard

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftGuardProofV1
