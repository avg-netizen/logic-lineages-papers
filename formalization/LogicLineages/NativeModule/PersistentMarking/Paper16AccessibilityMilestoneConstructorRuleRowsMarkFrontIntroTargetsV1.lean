module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)

/-- The existing report-producing front accepts the same exact newly packed
Mark and Lower raw rules, given the successful replacement leaf report. -/
def MarkLowerFrontIntro : Prop :=
  ∀ (leaves : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (f ty k bs es : OTerm α),
    let xm := ![markInput f bs,markPayload k,labelOutput f ty k bs z]
    let xl := ![labelOutput f ty (suc k) bs es,lowerPayload,labelOutput f ty k bs es]
    (Nonempty (Derivation B Γ (programGraph (leaves 0) (suc z) xm)) →
      Nonempty (Derivation B Γ (programGraph (labelFrontLeaf leaves 0) (suc z) xm))) ∧
    (Nonempty (Derivation B Γ (programGraph (leaves 1) (suc z) xl)) →
      Nonempty (Derivation B Γ (programGraph (labelFrontLeaf leaves 1) (suc z) xl)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroTargetsV1
