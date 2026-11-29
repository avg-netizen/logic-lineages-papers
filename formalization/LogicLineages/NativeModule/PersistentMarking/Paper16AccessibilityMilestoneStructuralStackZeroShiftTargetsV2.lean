module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! A simultaneous original raw-rank induction on the two zero-shift columns. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftGuard)

def zeroTerm {α : Type} (cutoff raw : OTerm α) : Formula α :=
  programGraph matrixShiftValue (suc raw) ![z,cutoff,raw]

def zeroArgs {α : Type} (cutoff raw : OTerm α) : Formula α :=
  programGraph (matrixArgumentValue matrixShiftBound) raw ![z,cutoff,raw]

def zeroColumns {α : Type} (T A : Program 1) (cutoff raw : OTerm α) : Formula α :=
  ((valid T raw).imp (zeroTerm cutoff raw)) ⊓ ((valid A raw).imp (zeroArgs cutoff raw))

def zeroMatrix {α : Type} (T A : Program 1) (raw : OTerm α) : Formula (α ⊕ Fin 1) :=
  zeroColumns T A (.var (.inr 0)) (raw.relabel Sum.inl)

def zeroAtRaw {α : Type} (T A : Program 1) (raw : OTerm α) : Formula α :=
  allBlock (zeroMatrix T A raw)

def zeroPredicate {α : Type} (T A : Program 1) : Formula (α ⊕ Fin 1) :=
  zeroAtRaw T A (.var (.inr 0))

def zeroEarlier {α : Type} (T A : Program 1) (raw : OTerm α) : Formula α :=
  below (zeroPredicate T A) raw

def ZeroShiftBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cutoff ty index : OTerm α),
    Nonempty (Derivation B Γ (zeroTerm cutoff
      (rawCons (numeral 1) (packedBody [ty,index]))))

def ZeroShiftPackedTerm : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag arity : Nat) (fields : List (OTerm α)) (cutoff : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    let raw := rawCons (numeral tag) (packedBody fields)
    (tag,arity) ∈ layout → fields.length = arity →
    Nonempty (Derivation B Γ (zeroEarlier T A raw)) →
    Nonempty (Derivation B Γ (valid T raw)) →
    Nonempty (Derivation B Γ (zeroTerm cutoff raw))

def ZeroShiftGuardStep : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    Nonempty (Derivation B Γ (zeroEarlier T A raw)) →
    Nonempty (Derivation B Γ (zeroAtRaw T A raw))

def StructuralZeroShift : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw cutoff : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid T raw)) →
      Nonempty (Derivation B Γ (zeroTerm cutoff raw))) ∧
    (Nonempty (Derivation B Γ (valid A raw)) →
      Nonempty (Derivation B Γ (zeroArgs cutoff raw))) ∧
    (Nonempty (Derivation B Γ (valid T raw)) →
      G B Γ (zeroShiftGuard T) (suc z) ![raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackZeroShiftTargetsV2
