module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

/-! Rebuild the original physical FAbs lambda emitter and closed front
from actual unit-shift, ordered append and parser reports. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (shiftArgsOne fAbsLiteral)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)

def OpenFAbsShiftArgsOneIntro : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw shifted : OTerm α),
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z raw shifted) →
    D B Γ (unary shiftArgsOne shifted raw)

def OpenFAbsPhysicalLiteral : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f dom cod label bs es b₁ e₁ e₂ parsed binder joined payload r : OTerm α),
    let q := labelOutput f (rawCons dom cod) (suc label) bs es
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z bs b₁) →
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z es e₁) →
    D B Γ (parserGraph (suc parsed) e₁) →
    D B Γ (consGraph binder (boundTerm dom z) z) →
    D B Γ (appendGraph joined parsed binder) →
    D B Γ (parserGraph (suc joined) e₂) →
    D B Γ (eqn r (fAbsLambdaTerm f dom cod label b₁ e₂)) →
    D B Γ (bit fAbsLiteral ![q,payload,r])

def OpenFAbsPhysicalClosedFront : Prop :=
  ∀ (V : Program 1) (leaves : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α))
    (f dom cod label bs es lifted extra parsed payload : OTerm α),
    let q := labelOutput f (rawCons dom cod) (suc label) bs es
    let r := fAbsLambdaTerm f dom cod label lifted extra
    let body := labelOutput f cod label lifted extra
    let xs := ![q,payload,r]
    D B Γ (bit (leaves 5) xs) →
    D B Γ (bit fAbsLiteral xs) →
    D B Γ (parserGraph (suc parsed) es) →
    D B Γ (unary V (suc z) body) →
    D B Γ (bit (fAbsClosedFrontLeaf V leaves 5) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV2
