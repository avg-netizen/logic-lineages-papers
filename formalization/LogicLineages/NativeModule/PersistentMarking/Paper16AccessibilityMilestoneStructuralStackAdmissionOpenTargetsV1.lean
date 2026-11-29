module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1

/-! Exact formation and inversion of both context-independent physical columns. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def valid {α : Type} (p : Program 1) (raw : OTerm α) : Formula α := programGraph p (suc z) ![raw]

def GuardAtoms : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ty index : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid T (namedTerm 0 ty index))) ↔ Nonempty (Derivation B Γ (valid Ty ty))) ∧
    (Nonempty (Derivation B Γ (valid T (namedTerm 1 ty index))) ↔ Nonempty (Derivation B Γ (valid Ty ty))) ∧
    (Nonempty (Derivation B Γ (valid T (typeLeafTerm ty))) ↔ Nonempty (Derivation B Γ (valid Ty ty)))

def GuardLambda : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dm child cd : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    G B Γ Ann cd ![child] →
    (Nonempty (Derivation B Γ (valid T (lambdaTerm dm child))) ↔
      Nonempty (Derivation B Γ (valid Ty dm ⊓ (valid Arrow (rawCons dm cd) ⊓ valid T child))))

def GuardOrdinary : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head base : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid T (ordinaryKey head base))) ↔
      Nonempty (Derivation B Γ (valid Head head ⊓ valid A base)))

def GuardNumbered : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head ty label base extra : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid T (numberedTerm head ty label base extra))) ↔
      Nonempty (Derivation B Γ (valid Head head ⊓ (valid Ty ty ⊓ (valid A base ⊓ valid A extra)))))

def GuardApplication : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom cod fn arg : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid T (auxiliaryTerm dom cod fn arg))) ↔
      Nonempty (Derivation B Γ (valid Ty dom ⊓ (valid Ty cod ⊓ (valid T fn ⊓ valid T arg)))))

def GuardArgCons : Prop :=
  ∀ (Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head tail : OTerm α),
    let T := termGuard Ann Ty Head Arrow
    let A := argsGuard Ann Ty Head Arrow
    (Nonempty (Derivation B Γ (valid A (rawCons head tail))) ↔
      Nonempty (Derivation B Γ (valid T head ⊓ valid A tail)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1
