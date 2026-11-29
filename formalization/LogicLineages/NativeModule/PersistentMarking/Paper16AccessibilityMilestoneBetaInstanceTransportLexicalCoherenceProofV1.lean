module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalPositiveBranchProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryValue binaryRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestEvaluationProof (exactEqualityEvaluation)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization List.Vector
open NumberedWindowInternalCoverLambdaLexicalPositiveBranchProof (unitCheckedBranch)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1 (exact_LexicalComposeTwo)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1

attribute [local irreducible] programGraph

theorem exact_CoherentBaseFit : CoherentBaseFit := by
  intro s old lexical oldFit lexFit ctx raw
  rw [coherentBase,evalBranch,evalNormalize,intrinsicAgreement,exact_LexicalComposeTwo,
    exactEqualityEvaluation,oldFit ctx raw,lexFit ctx raw]
  simp

private theorem vectorGraph {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (P : Program 2) (val left right : OTerm α) :
    D B Γ (graph2 P val left right) ↔ D B Γ (programGraph P val ![left,right]) := by
  have tape : (Fin.cons left (Fin.cons right Fin.elim0) : Fin 2 → OTerm α) = ![left,right] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
  change D B Γ (programGraph P val (Fin.cons left (Fin.cons right Fin.elim0))) ↔ _
  rw [tape]

theorem exact_OpenCoherentBase : OpenCoherentBase := by
  intro old lexical B α Γ ctx raw ty
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let Eq := intrinsicAgreement old lexical
  let out := suc ty
  constructor
  · intro h
    have ⟨check,prior⟩ := unitCheckedBranch Eq old ctx raw ty
      ((vectorGraph (coherentBase old lexical) out ctx raw).mp h)
    refine ⟨(vectorGraph old out ctx raw).mpr prior,?_⟩
    apply (vectorGraph lexical out ctx raw).mpr
    apply programCases lexical xs (programGraph lexical out xs)
    intro β j Δ value keep run
    simp only [xs,binaryInputsRename] at run
    have seen := renameInto prior j Δ keep
    have tested := renameInto check j Δ keep
    simp only [out,programRename,binaryInputsRename,sucRelabel,zRelabel] at seen tested
    let n := suc (ty.relabel j)
    let ys : Fin 2 → OTerm β := ![ctx.relabel j,raw.relabel j]
    have same := binaryRecover equalityTest old lexical (suc z) n value ys tested seen run
    have equality := (equalityOfAcceptance n value same).map symm
    simp only [xs,out,programRename,binaryInputsRename,sucRelabel]
    exact outputTransport lexical value n ys equality run
  · rintro ⟨p,l⟩
    have original := (vectorGraph old out ctx raw).mp p
    have factored := (vectorGraph lexical out ctx raw).mp l
    have same : D B Γ (programGraph Eq (suc z) xs) :=
      binaryValue equalityTest old lexical (suc z) out out xs (equalitySelf out) original factored
    apply (vectorGraph (coherentBase old lexical) out ctx raw).mpr
    exact successorBranchIntro (normalize Eq) (constantZero 2) old out z xs
      (normalizeAccept Eq xs same) original

#print axioms exact_CoherentBaseFit
#print axioms exact_OpenCoherentBase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceProofV1
