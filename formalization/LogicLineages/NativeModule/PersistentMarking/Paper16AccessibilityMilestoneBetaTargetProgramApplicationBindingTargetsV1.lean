module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedEmitter (rawCodomain)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationAddress)

structure ParsedBetaOperands (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (x u ctx result dom cod fn arg : OTerm α) : Prop where
  functionAddress : D B Γ (addressReport x ctx result fn)
  argumentAddress : D B Γ (addressReport u ctx dom arg)
  functionType : D B Γ (eqn result (rawCons dom cod))
  codomain : D B Γ (unary rawCodomain cod x)

def ParsedBetaOperandReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u ctx result dom cod fn arg : OTerm α),
    D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    ParsedBetaOperands B Γ x u ctx result dom cod fn arg

def ApplicationAddressFromAcceptance : Prop :=
  ∀ (i : Program 1) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u t y : OTerm α),
    D B Γ (programGraph (applicationGuard i L) (suc z) ![x,u,t]) →
    D B Γ (programGraph (applicationAddress L) t ![x,u,y])

/-- Match the live application least to its supplied, independently
reported operand coordinates. The exact original seed and address
selector are functional on the same x/u inputs. -/
def AcceptedApplicationAtParsed : Prop :=
  ∀ (i : Program 1) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u t ctx result dom cod fn arg : OTerm α) (goal : Formula α),
    D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    D B Γ (programGraph (applicationGuard i L) (suc z) ![x,u,t]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (chosen : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph L (suc chosen) ![ctx.relabel j,cod.relabel j,
        auxiliaryTerm (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j)]) →
      D B Δ (eqn (t.relabel j) (addressTerm (ctx.relabel j) (cod.relabel j) chosen)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingTargetsV1

