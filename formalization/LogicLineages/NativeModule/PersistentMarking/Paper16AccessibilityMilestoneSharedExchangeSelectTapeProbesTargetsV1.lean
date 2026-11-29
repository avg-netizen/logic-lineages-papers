module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesTargetsV1

/-! Original Select programs read the same retained flag, index and ordered
parser from the exact source or image tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectParsed rawSelectDrop rawSelectFlag)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
  (rawSelectDecoded rawSelectSeed rawSelectLookupCheck)
open SourceComputabilityFormulaSupportProof (numeral)

structure SelectTapeShape (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (q payload head ann label bs es flag index domains : OTerm α) (extra : Bool) : Prop where
  numbered : D B Γ (eqn q (labelOutput head ann (suc label) bs es))
  payloadFields : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains])))
  flagValue : if extra then (∃ pre : OTerm α, D B Γ (eqn flag (suc pre))) else D B Γ (eqn flag z)

def OpenSelectTapeDecoder : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label bs es flag index domains code parserOut : OTerm α) (extra : Bool),
    SelectTapeShape B Γ q payload f ann label bs es flag index domains extra →
    D B Γ (unary parsedPayload code (if extra then es else bs)) →
    D B Γ (parserGraph parserOut (if extra then es else bs)) →
    D B Γ (programGraph rawSelectDecoded code ![q,payload,r] ⊓
      programGraph rawSelectParsed parserOut ![q,payload,r])

def OpenSelectTapeLookupDrop : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label bs es flag index domains code picked suffix : OTerm α) (extra : Bool),
    SelectTapeShape B Γ q payload f ann label bs es flag index domains extra →
    D B Γ (programGraph rawSelectDecoded code ![q,payload,r]) →
    D B Γ (lookupGraph picked index code) →
    D B Γ (dropGraph suffix index code) →
    D B Γ (memberGraph code picked) →
    D B Γ (programGraph rawSelectSeed picked ![q,payload,r] ⊓
      (programGraph rawSelectDrop suffix ![q,payload,r] ⊓ bit rawSelectLookupCheck ![q,payload,r]))

def SelectSourceParseDrop : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label bs es flag index domains code : OTerm α) (extra : Bool) (goal : Formula α),
    SelectTapeShape B Γ q payload f ann label bs es flag index domains extra →
    D B Γ (unary parsedPayload code (if extra then es else bs)) →
    D B Γ (bit (nonzeroBit rawSelectParsed) ![q,payload,r]) →
    D B Γ (bit (nonzeroBit rawSelectDrop) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (tail : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc (code.relabel j)) ((if extra then es else bs).relabel j)) →
      D B Δ (dropGraph (suc tail) (index.relabel j) (code.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

def RetapeSelectFlag : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r q' r' payload flag index domains : OTerm α),
    D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains]))) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    D B Γ (bit rawSelectFlag ![q',payload,r'])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
