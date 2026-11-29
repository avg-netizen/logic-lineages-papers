module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Internal introduction rules for the selected, executed constructor comparator. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} {x' x : OTerm α}

theorem eitherAcceptLeft (p q : Program 2)
    (h : Nonempty (Derivation B Γ (Accepted p x' x))) :
    Nonempty (Derivation B Γ (Accepted (either p q) x' x)) :=
  successorBranchIntro (normalize p) (normalize q) (constantOne 2) (suc z) z ![x',x]
    (normalizeAccept p ![x',x] h) (oneConstantValue ![x',x])

theorem eitherAcceptRight (p q : Program 2)
    (h : Nonempty (Derivation B Γ (Accepted q x' x))) :
    Nonempty (Derivation B Γ (Accepted (either p q) x' x)) := by
  let left := Accepted p x' x
  apply stationaryCases ⟨excludedMiddle left⟩
  · exact eitherAcceptLeft p q
      (show Nonempty (Derivation B (left :: Γ) left) from hyp)
  · have noLeft : Nonempty (Derivation B (left.not :: Γ) left.not) := hyp
    exact zeroBranchIntro (normalize p) (normalize q) (constantOne 2) (suc z) ![x',x]
      (normalizeReject p ![x',x] noLeft) (normalizeAccept q ![x',x] (wk h))

theorem compareValueAccepted (cmp : Program 2) (p : Program 1) (u' u : OTerm α)
    (new : Nonempty (Derivation B Γ (unary p u' x')))
    (old : Nonempty (Derivation B Γ (unary p u x)))
    (held : Nonempty (Derivation B Γ (Accepted cmp u' u))) :
    Nonempty (Derivation B Γ (Accepted (compareValues cmp p) x' x)) := by
  apply compositionValue cmp ![atEndpoint p 0,atEndpoint p 1] (suc z) ![x',x] ![u',u] held
  intro i
  exact Fin.cases (atEndpointValue p 0 ![x',x] u' new)
    (Fin.cases (atEndpointValue p 1 ![x',x] u old) (fun j => Fin.elim0 j)) i

theorem exact_ConstructorComparisonIntro : ConstructorComparisonIntro := by
  intro d Q bf ef B α Γ x' x
  let be := multisetEarlier d Q.base bf
  let ee := multisetEarlier d Q.extras ef
  let labelTail := conjunction labelSame ee
  let labels := either labelEarlier labelTail
  let baseTail := conjunction (baseSame Q) labels
  let bases := either be baseTail
  let rankTail := conjunction (rankSame Q) bases
  have joinRank (h : Nonempty (Derivation B Γ (Accepted (rankSame Q) x' x)))
      (next : Nonempty (Derivation B Γ (Accepted bases x' x))) :
      Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) x' x)) :=
    eitherAcceptRight (rankEarlier Q) rankTail (conjunctionAccept (rankSame Q) bases ![x',x] h next)
  have joinBase (h : Nonempty (Derivation B Γ (Accepted (baseSame Q) x' x)))
      (next : Nonempty (Derivation B Γ (Accepted labels x' x))) :
      Nonempty (Derivation B Γ (Accepted bases x' x)) :=
    eitherAcceptRight be baseTail (conjunctionAccept (baseSame Q) labels ![x',x] h next)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r' r new old desc
    exact eitherAcceptLeft (rankEarlier Q) rankTail
      (compareValueAccepted ltTest Q.rank r' r new old (acceptOfLess r' r desc))
  · intro r new old desc
    exact joinRank (compareValueAccepted equalityTest Q.rank r r new old (equalitySelf r))
      (eitherAcceptLeft be baseTail desc)
  · intro r m newRank oldRank newBase oldBase newHead oldHead
    have numbered := atEndpointValue numberedHeader 0 ![x',x] (suc z) newHead
    have ordinary := atEndpointValue ordinaryHeader 1 ![x',x] (suc z) oldHead
    let finCase := conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
    have source := eitherAcceptLeft (atEndpoint ordinaryHeader 1) finCase ordinary
    have desc : Nonempty (Derivation B Γ (Accepted labelEarlier x' x)) :=
      conjunctionAccept (atEndpoint numberedHeader 0) (either (atEndpoint ordinaryHeader 1) finCase)
        ![x',x] numbered source
    exact joinRank (compareValueAccepted equalityTest Q.rank r r newRank oldRank (equalitySelf r))
      (joinBase (compareValueAccepted equalityTest Q.base m m newBase oldBase (equalitySelf m))
        (eitherAcceptLeft labelEarlier labelTail desc))
  · intro r m k' k newRank oldRank newBase oldBase newHead oldHead newLabel oldLabel small
    have numbered := atEndpointValue numberedHeader 0 ![x',x] (suc z) newHead
    have oldNumbered := atEndpointValue numberedHeader 1 ![x',x] (suc z) oldHead
    have less := compareValueAccepted ltTest finiteLabelValue k' k newLabel oldLabel
      (acceptOfLess k' k small)
    let finCase := conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
    have fin : Nonempty (Derivation B Γ (Accepted finCase x' x)) :=
      conjunctionAccept (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
        ![x',x] oldNumbered less
    have desc : Nonempty (Derivation B Γ (Accepted labelEarlier x' x)) :=
      conjunctionAccept (atEndpoint numberedHeader 0) (either (atEndpoint ordinaryHeader 1) finCase)
        ![x',x] numbered (eitherAcceptRight (atEndpoint ordinaryHeader 1) finCase fin)
    exact joinRank (compareValueAccepted equalityTest Q.rank r r newRank oldRank (equalitySelf r))
      (joinBase (compareValueAccepted equalityTest Q.base m m newBase oldBase (equalitySelf m))
        (eitherAcceptLeft labelEarlier labelTail desc))
  · intro r m newRank oldRank newBase oldBase sameLabel desc
    exact joinRank (compareValueAccepted equalityTest Q.rank r r newRank oldRank (equalitySelf r))
      (joinBase (compareValueAccepted equalityTest Q.base m m newBase oldBase (equalitySelf m))
        (eitherAcceptRight labelEarlier labelTail
          (conjunctionAccept labelSame ee ![x',x] sameLabel desc)))

#print axioms exact_ConstructorComparisonIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
