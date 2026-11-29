module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1

/-! The original decoded constructor fold keeps the physical typed head and
tail reports. Its optional prepend has the same output when the head-address
report transfers and the mapped tails agree. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (childAddress addressSlots prependSlot)

def PrependSlotEqualOfChildTransfer : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx a b leftTail rightTail x y : OTerm α),
    D B Γ (eqn leftTail rightTail) →
    D B Γ (programGraph (prependSlot L types) x ![a,leftTail,ctx]) →
    D B Γ (programGraph (prependSlot L types) y ![b,rightTail,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (address : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (childAddress L types) address ![ctx.relabel j,a.relabel j]) →
      D B Δ (programGraph (childAddress L types) address ![ctx.relabel j,b.relabel j])) →
    D B Γ (eqn x y)

def OpenLexicalAddressSlotsCons : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (L : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw h t ty scratch tailScratch out : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (eqn raw (rawCons h t)) →
    D B Γ (consGraph scratch h tailScratch) →
    D B Γ (lexicalReport A ctx raw ty) →
    D B Γ (programGraph (addressSlots L types) out ![scratch,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (headTy tailTy mapped : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalReport P (ctx.relabel j) (h.relabel j) headTy) →
      D B Δ (lexicalReport A (ctx.relabel j) (t.relabel j) tailTy) →
      D B Δ (programGraph (addressSlots L types) mapped ![tailScratch.relabel j,ctx.relabel j]) →
      D B Δ (programGraph (prependSlot L types) (out.relabel j) ![h.relabel j,mapped,ctx.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotTargetsV1
