module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressEraseTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions

/-! Forward memberhood of the actual physical child during address mapping
and sorting. The exact original erase and reinsert reports witness the
path through both scratch programs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMemberTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (insert sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)
open SourceComputabilityFormulaSupportProof (allOne)

def insertedMember {α : Type} (code needle out : OTerm α) : Formula α :=
  (programGraph insert out ![code,needle]).imp (memberGraph out needle)

def allInsertedBody {α : Type} (code needle : OTerm α) : Formula (α ⊕ Fin 1) :=
  insertedMember (code.relabel Sum.inl) (needle.relabel Sum.inl) (.var (.inr 0))

def allInserted {α : Type} (code needle : OTerm α) : Formula α :=
  allOne (allInsertedBody code needle)

def insertionMotive {α : Type} (needle : OTerm α) : Formula (α ⊕ Fin 1) :=
  allInserted (.var (.inr 0)) (needle.relabel Sum.inl)

def OpenInsertionKeepsNeedle : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code needle out : OTerm α),
    D B Γ (programGraph insert out ![code,needle]) → D B Γ (memberGraph out needle)

def OpenSortKeepsMember : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code needle out : OTerm α),
    D B Γ (unary sort out code) → D B Γ (memberGraph code needle) → D B Γ (memberGraph out needle)

def OpenAddressSlotsKeepsMember : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw ctx seed value out : OTerm α),
    D B Γ (memberGraph raw seed) →
    D B Γ (programGraph (childAddress L types) (suc value) ![ctx,seed]) →
    D B Γ (programGraph (addressSlots L types) out ![raw,ctx]) →
    D B Γ (memberGraph out (suc value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectMemberTargetsV2
