module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons hopCodeTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralBetaLeafProof (instanceAt)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationAddress)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2

/-- The certificate holds the exact original raw source, singleton
output, and destination representative. -/
def WitnessCertificateValue : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q r after : OTerm α),
    D B Γ (programGraph witnessCertificate (hopCodeTerm after q (rootWitnessTerm betaPayload) r)
      ![q,r,after])

/-- Enter a candidate source when both original checks accept its
actual certificate, with the actual raw singleton computation. -/
def WitnessCheckIntro : Prop :=
  ∀ (p h L : Program 3) (U : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u y pool q ctx ty after r t : OTerm α),
    D B Γ (programGraph (applicationAddress L) t ![x,u,y]) →
    D B Γ (programGraph p (suc z) ![x,u,t]) →
    D B Γ (addressReport y ctx ty after) →
    D B Γ (programGraph (instanceAt U) (suc r) ![q,z,z]) →
    D B Γ (programGraph h (suc z) ![t,hopCodeTerm after q (rootWitnessTerm betaPayload) r,y]) →
    D B Γ (acceptEdge (witnessCheck p h L U) (rawCons x u) y q pool)

/-- Open the raw candidate using its real tape outputs. The exact
tag-six witness and the decoded intermediate application are retained. -/
def WitnessCheckCases : Prop :=
  ∀ (p h L : Program 3) (U : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u y pool q : OTerm α) (goal : Formula α),
    D B Γ (acceptEdge (witnessCheck p h L U) (rawCons x u) y q pool) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (t after r : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (programGraph p (suc z) ![x.relabel j,u.relabel j,t]) →
      D B Δ (programGraph h (suc z) ![t,
        hopCodeTerm after (q.relabel j) (rootWitnessTerm betaPayload) r,y.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2

