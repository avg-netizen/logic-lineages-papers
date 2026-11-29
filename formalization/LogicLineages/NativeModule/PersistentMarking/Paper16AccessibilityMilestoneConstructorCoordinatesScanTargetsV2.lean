module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Witness selection for the direct-multiset branches of (L). The
bounded recursion uses its original selected caller fuel and verifier.
Below its bound, one held successful candidate suffices for a verified
selected result at the same source/target list codes. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (existsOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (scanWitness)

def checkedCertificate {α : Type} (direct : Program 3) (s t w : OTerm α) : Formula α :=
  programGraph direct (suc z) ![s,w,t]

def scanGraph {α : Type} (direct : Program 3) (fuel s t out : OTerm α) : Formula α :=
  programGraph (scanWitness direct) out ![fuel,s,t]

def goodScanRow {α : Type} (direct : Program 3) (fuel s t w : OTerm α) : Formula α :=
  scanGraph direct fuel s t (suc w) ⊓ checkedCertificate direct s t w

def goodScanBinder {α : Type} (direct : Program 3) (fuel s t : OTerm α) : Formula (α ⊕ Fin 1) :=
  goodScanRow direct (fuel.relabel Sum.inl) (s.relabel Sum.inl) (t.relabel Sum.inl) (.var (.inr 0))

def goodScan {α : Type} (direct : Program 3) (fuel s t : OTerm α) : Formula α :=
  existsOne (goodScanBinder direct fuel s t)

def ScanAtCurrent : Prop :=
  ∀ (direct : Program 3) (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fuel s t : OTerm α),
    Nonempty (Derivation body Γ (checkedCertificate direct s t fuel)) →
    Nonempty (Derivation body Γ (scanGraph direct (suc fuel) s t (suc fuel)))

def ScanPreservesGood : Prop :=
  ∀ (direct : Program 3) (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fuel s t : OTerm α),
    Nonempty (Derivation body Γ (goodScan direct fuel s t)) →
    Nonempty (Derivation body Γ (goodScan direct (suc fuel) s t))

def ScanCompleteBelowBound : Prop :=
  ∀ (direct : Program 3) (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fuel s t witness : OTerm α),
    Nonempty (Derivation body Γ (checkedCertificate direct s t witness)) →
    Nonempty (Derivation body Γ (ltF witness fuel)) →
    Nonempty (Derivation body Γ (goodScan direct fuel s t))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
