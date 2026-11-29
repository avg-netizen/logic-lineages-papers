module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryValue)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeValue)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalControlGraphValueProof (equalsOneZeroValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (eqRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalCompare : OpenLexicalCompare := by
  intro arity L R arm B α Γ tape left right need l r
  let test := eqRequirements L R
  let exactEq := eqn left right
  let consumed := programGraph arm (suc need) tape
  constructor
  · intro observed
    apply formulaCases exactEq (exactEq ⊓ consumed)
    · have same : D B (exactEq :: Γ) exactEq := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have got : D B (exactEq :: Γ) (programGraph test (suc z) tape) :=
        binaryValue equalityTest L R (suc z) left right tape
          (equalityOfEqual left right same) (withHyp l exactEq) (withHyp r exactEq)
      have run := successorBranchElim (normalize test) (constantZero arity) arm
        (suc need) z tape (normalizeAccept test tape got) (withHyp observed exactEq)
      exact andIntro same run
    · have diff : D B (exactEq.not :: Γ) exactEq.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have no : D B (exactEq.not :: Γ) (programGraph test z tape) :=
        binaryValue equalityTest L R z left right tape
          (equalityReject left right diff) (withHyp l exactEq.not) (withHyp r exactEq.not)
      have run := zeroBranchElim (normalize test) (constantZero arity) arm
        (suc need) tape (normalizeValue test z z tape equalsOneZeroValue no) (withHyp observed exactEq.not)
      obtain ⟨bad⟩ := valueUnique (constantZero arity) (suc need) z tape run (constantZeroValue tape)
      exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro reports
    have got : D B Γ (programGraph test (suc z) tape) :=
      binaryValue equalityTest L R (suc z) left right tape
        (equalityOfEqual left right (andLeft reports)) l r
    exact successorBranchIntro (normalize test) (constantZero arity) arm
      (suc need) z tape (normalizeAccept test tape got) (andRight reports)

#print axioms exact_OpenLexicalCompare

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenProofV1
