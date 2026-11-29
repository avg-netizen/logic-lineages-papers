module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (equalEqn valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z hopCodeTerm hopCertified)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename edgeCodeRename)
open NumberedWindowInternalSparsePathEnvelopeOpenChecks (exact_OpenHopEnvelope)
open NumberedWindowInternalSparsePathEnvelope (hopSource hopWitness hopRawTarget)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open NumberedWindowInternalSparsePathSuccessfulAdvanceSyntaxProof (fieldsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceWitnessProof (reportCases)
open NumberedWindowInternalOriginalOneHopInversionProof (exact_OneHopRawInversionAtReports)
open Paper16AccessibilityMilestoneBetaTargetProgramHopTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem renameHop {β : Type} (t q w r : OTerm α) (j : α → β) :
    (hopCodeTerm t q w r).relabel j =
      hopCodeTerm (t.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) := by
  simp only [hopCodeTerm,rawConsRename,edgeCodeRename,sucRelabel,zRelabel]

private theorem moveInputs {n : Nat} (p : Program n) (out : OTerm α)
    (xs ys : Fin n → OTerm α) (coordinates : ∀ k, D B Γ (eqn (xs k) (ys k)))
    (accepted : D B Γ (programGraph p out xs)) : D B Γ (programGraph p out ys) := by
  unfold programGraph at accepted ⊢
  apply graphInputTransport B α n Γ (OrdinaryArithmetic.graphFormula p) out xs ys _ accepted
  intro k
  rw [onEquality]
  exact coordinates k

theorem exact_LiteralHopCalls : LiteralHopCalls := by
  intro cv tv raw L B α Γ x y ctx ty before after q witness r left right step
  let hd := hopCodeTerm after q witness r
  have detected := exact_OneHopRawInversionAtReports cv tv raw L x hd y ctx ty before after
    left right step
  apply reportCases raw L ctx ty before hd after
    (hopCalls raw L ctx ty before hd after q witness r) detected
  intro β j Δ actualQ actualW actualR _ opened
  simp only [fieldsRename,hd,renameHop] at opened ⊢
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := before.relabel j
  let b := after.relabel j
  let q₁ := q.relabel j
  let w₁ := witness.relabel j
  let r₁ := r.relabel j
  let k := hopCodeTerm b q₁ w₁ r₁
  obtain ⟨literal⟩ := exact_OpenHopEnvelope B β k b q₁ w₁ r₁
  have identity : D B Δ (equal k (hopCodeTerm b q₁ w₁ r₁)) := by
    rw [equalEqn]
    exact ⟨refl k⟩
  obtain ⟨expected⟩ := closedApply ⟨Derivation.conjunctionLeft literal⟩ identity
  obtain ⟨checked⟩ := opened
  let actual := Derivation.conjunctionLeft checked
  let expectedFields := Derivation.conjunctionRight (Derivation.conjunctionRight expected)
  let actualFields := Derivation.conjunctionRight (Derivation.conjunctionRight actual)
  have qEq := valueUnique hopSource actualQ q₁ ![k]
    ⟨Derivation.conjunctionLeft actualFields⟩ ⟨Derivation.conjunctionLeft expectedFields⟩
  have wEq := valueUnique hopWitness actualW w₁ ![k]
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight actualFields)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight expectedFields)⟩
  have rEq := valueUnique hopRawTarget actualR r₁ ![k]
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight actualFields)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight expectedFields)⟩
  let calls := Derivation.conjunctionRight checked
  let minima := Derivation.conjunctionRight calls
  have cEq : D B Δ (eqn c c) := ⟨refl c⟩
  have tEq : D B Δ (eqn t t) := ⟨refl t⟩
  have rawAt := moveInputs raw (suc z) ![c,t,actualQ,actualW,actualR] ![c,t,q₁,w₁,r₁]
    (fun i => Fin.cases cEq (Fin.cases tEq (Fin.cases qEq (Fin.cases wEq
      (Fin.cases rEq (fun e => Fin.elim0 e))))) i) ⟨Derivation.conjunctionLeft calls⟩
  have srcAt := moveInputs L (suc a) ![c,t,actualQ] ![c,t,q₁]
    (fun i => Fin.cases cEq (Fin.cases tEq (Fin.cases qEq (fun e => Fin.elim0 e))) i)
    ⟨Derivation.conjunctionLeft minima⟩
  have dstAt := moveInputs L (suc b) ![c,t,actualR] ![c,t,r₁]
    (fun i => Fin.cases cEq (Fin.cases tEq (Fin.cases rEq (fun e => Fin.elim0 e))) i)
    ⟨Derivation.conjunctionRight minima⟩
  obtain ⟨rawAt⟩ := rawAt
  obtain ⟨srcAt⟩ := srcAt
  obtain ⟨dstAt⟩ := dstAt
  exact ⟨Derivation.conjunctionIntroduction expected
    (Derivation.conjunctionIntroduction rawAt (Derivation.conjunctionIntroduction srcAt dstAt))⟩

#print axioms exact_LiteralHopCalls

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopProofV2
