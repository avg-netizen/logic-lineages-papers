module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

/-! The same physical Stat payload supplies the strict removed-to-added
scan on the original lambda-peel and Mark/Lower atom programs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowRootDispatchAlgorithm (parts)
open NumberedWindowStatAlgorithm (markHere peel)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (either)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (statPartitionList PhysicalStatBagReads)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (onStatPair statPeelPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)

def statMarkPair (Decl : Program 1) : Program 2 :=
  .composition (onStatPair (either (statAtomicOrdinary Decl) statAtomicNumbered)) ![statPeelPair]

def rawStatMarkCheck (Decl : Program 1) : Program 3 :=
  .composition (allStatRemoved (statMarkPair Decl)) ![statPartitionList 2,statPartitionList 1]

def statMarkFrontLeaf (Decl : Program 1) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 4 then conjunction (old tag) (rawStatMarkCheck Decl) else old tag

def StatMarkPairNumeric : Prop :=
  ∀ (Decl : Program 1), DeclarationTypeFit Decl → ∀ (q r : Nat),
    evaluate (statMarkPair Decl) (q ::ᵥ r ::ᵥ nil) = (markHere (peel q (q,r))).toNat

def RawStatMarkCheckNumeric : Prop :=
  ∀ (Decl : Program 1), DeclarationTypeFit Decl →
  ∀ (entries : Entries) (heads : List Nat) (q payload r : Nat) (fields : List Nat),
    unpackNode payload = some (4,fields) →
    parts (NumberedWindowRootDispatchAlgorithm.fixed entries heads) q r 4 fields = true →
    evaluate (rawStatMarkCheck Decl) (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

def StatMarkFrontLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Decl : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    DeclarationTypeFit Decl → LeafFit rules old → LeafFit rules (statMarkFrontLeaf Decl old)

def OpenPhysicalStatMarkScan : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r part kept removed added base target src dst ks rs ads left right : OTerm α),
    D B Γ (eqn payload (rawCons (numeral 4) (packedBody [part]))) →
    D B Γ (eqn part (rawCons (numeral 0) (packedBody [kept,removed,added]))) →
    PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
    D B Γ (programGraph (rawStatMarkCheck Decl) (suc z) ![q,payload,r]) →
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![ads,rs])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
