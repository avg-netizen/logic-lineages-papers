module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectRouteReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

/-! Frozen target SHA-256 `ab6450e4f548c23ccb8a1aadec98d555c19539b1d6c458a07438074de31db518`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1 (parsedPayloadReport nonzeroSelectProbe)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_OpenSelectTapeDecoder exact_OpenSelectTapeLookupDrop)
open Paper16AccessibilityMilestoneSharedExchangeSelectRouteReplayProofV1 (exact_OpenSelectRouteReplayLeaf)
open Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootIntroProofV1 (exact_SelectTypedRootIntro)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectParsed rawSelectDrop)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

theorem exact_OpenSelectIndexedTypedReplay : OpenSelectIndexedTypedReplay := by
  intro S K C s Ann V rawT T U rawBase base origin leaves leaf old M domains τ B α Γ
    arg depth ctx ty r f ann label bs es flag index types decoded suffix picked image extra q payload w xs
    route flagValue owner domainAt target imageAnn flagAt atImage windows
  let mappedArgs := if extra then es else bs
  have physical : SelectTapeShape B Γ q payload f ann label bs es flag index types extra :=
    ⟨⟨refl _⟩,⟨refl _⟩,flagValue⟩
  have dec : D B Γ (unary parsedPayload decoded mappedArgs) := parsedPayloadReport decoded mappedArgs atImage.parsed
  have parsers := exact_OpenSelectTapeDecoder B α Γ q payload r f ann label bs es flag index types
    decoded (suc decoded) extra physical dec atImage.parsed
  have probes := exact_OpenSelectTapeLookupDrop B α Γ q payload r f ann label bs es flag index types
    decoded image suffix extra physical (andL parsers) atImage.lookup atImage.dropped atImage.member
  have parseBit := nonzeroSelectProbe rawSelectParsed q payload r (suc decoded) (andR parsers) ⟨sucNeZero decoded⟩
  have dropBit := nonzeroSelectProbe rawSelectDrop q payload r suffix (andL (andR probes)) atImage.nonzero
  have produced := exact_OpenSelectRouteReplayLeaf V Ann K origin domains τ B α Γ q payload r f ann label bs es
    flag index types image extra route physical owner domainAt target imageAnn windows.sourceSyntax windows.targetSyntax
    (andL probes) (andR (andR probes)) flagAt parseBit dropBit
  have raw := exact_SelectTypedRootIntro S K C s Ann V rawT T U rawBase base origin B α Γ ctx ty f ann label bs es
    flag index types r produced.1 produced.2.1 produced.2.2.1 produced.2.2.2 windows
  exact ⟨raw.1,raw.2,produced.2.2.2⟩

#print axioms exact_OpenSelectIndexedTypedReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayProofV1
