module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1

/-! Every actual kept, removed and added occurrence comes from an original
typed root endpoint via the appropriate original partition permutation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMembersTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1 (memberType)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

structure PhysicalStatMembers (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (src dst ks rs ads : OTerm α) : Prop where
  kept : ∀ q, D B Γ (memberGraph ks q) → D B Γ (memberGraph src q) ∧ D B Γ (memberGraph dst q)
  removed : ∀ q, D B Γ (memberGraph rs q) → D B Γ (memberGraph src q)
  added : ∀ q, D B Γ (memberGraph ads q) → D B Γ (memberGraph dst q)

def PhysicalStatMembersFromBags : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (base target kept removed added src dst ks rs ads left right : OTerm α),
    PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
    PhysicalStatBags B Γ src dst rs left right →
    PhysicalStatMembers B Γ src dst ks rs ads

def TypedStatMembersFromBags : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1),
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Pa := typedArgsPrograms s F Decl DA R TV HV
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx base target kept removed added src dst ks rs ads left right sourceTypes targetTypes : OTerm α),
      PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
      PhysicalStatBags B Γ src dst rs left right →
      D B Γ (lexicalReport Pa ctx base sourceTypes) →
      D B Γ (lexicalReport Pa ctx target targetTypes) →
      (∀ q, D B Γ (memberGraph ks q) → D B Γ (memberType Pl ctx q)) ∧
      (∀ q, D B Γ (memberGraph rs q) → D B Γ (memberType Pl ctx q)) ∧
      (∀ q, D B Γ (memberGraph ads q) → D B Γ (memberType Pl ctx q))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMembersTargetsV1
