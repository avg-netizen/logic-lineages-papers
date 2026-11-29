module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelConstructorListTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Pair induction for actual typed constructor-list transport. All context,
rigid fields, original parent rank, current dense front, remaining lists,
physical whole-list outputs, independent list types and selected output
are universally quantified at each actual list-pair rank. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1 (typedParallelBelow)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def listFoldFacts {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (v : Fin 15 → OTerm α) : Formula α :=
  let parent := slotParent numbered extras (v 2) (v 3) (v 4) (v 5)
  typedParallelBelow Q L Raw (v 6) ⊓
    (ltF (pairTerm (v 8) (v 9)) (v 6) ⊓
      (windowAt Q (v 0) (v 1) (parent (v 10)) ⊓
        (windowAt Q (v 0) (v 1) (parent (v 11)) ⊓
          (lexicalReport Args (v 0) (v 8) (v 12) ⊓
            (lexicalReport Args (v 0) (v 9) (v 13) ⊓
              (imageRelation (parallelRelation Raw) false (v 8) (v 9) ⊓
                (programGraph sparsePrepend (v 10) ![v 7,v 8] ⊓
                  (programGraph sparsePrepend (v 11) ![v 7,v 9] ⊓
                    programGraph L (suc (v 14)) ![v 0,v 1,parent (v 10)]))))))))

def listFoldBefore {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) : Formula α :=
  eqn (pairTerm (v 8) (v 9)) key ⊓ listFoldFacts Args Q L Raw numbered extras v

def listFoldLaw {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) (v : Fin 15 → OTerm α) : Formula α :=
  (listFoldBefore Args Q L Raw numbered extras key v).imp
    (programGraph L (suc (v 14)) ![v 0,v 1,slotParent numbered extras (v 2) (v 3) (v 4) (v 5) (v 11)])

def listFoldBody {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) : Formula (α ⊕ Fin 15) :=
  listFoldLaw Args Q L Raw numbered extras (key.relabel Sum.inl) (fun i => .var (.inr i))

def listFoldAt {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) : Formula α :=
  allBlock (listFoldBody Args Q L Raw numbered extras key)

def listFoldPredicate {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) : Formula (α ⊕ Fin 1) :=
  listFoldAt Args Q L Raw numbered extras (.var (.inr 0))

def listFoldBelow {α : Type} (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) (key : OTerm α) : Formula α :=
  below (listFoldPredicate Args Q L Raw numbered extras) key

def ConstructorListStep (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2)
    (numbered extras : Bool) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (key : OTerm α) (v : Fin 15 → OTerm α),
    D B Γ (listFoldBelow Args Q L Raw numbered extras key) →
    D B Γ (listFoldBefore Args Q L Raw numbered extras key v) →
    G B Γ L (suc (v 14)) ![v 0,v 1,slotParent numbered extras (v 2) (v 3) (v 4) (v 5) (v 11)]

def ConstructorListFromStep : Prop :=
  ∀ (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2) (numbered extras : Bool),
    ConstructorListStep Args Q L Raw numbered extras →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (v : Fin 15 → OTerm α),
      D B Γ (listFoldFacts Args Q L Raw numbered extras v) →
      G B Γ L (suc (v 14)) ![v 0,v 1,slotParent numbered extras (v 2) (v 3) (v 4) (v 5) (v 11)]

def PreviousConstructorList : Prop :=
  ∀ (Args : LexicalPrograms) (Q L : Program 3) (Raw : Program 2) (numbered extras : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (key : OTerm α) (v : Fin 15 → OTerm α),
    D B Γ (ltF (pairTerm (v 8) (v 9)) key) →
    D B Γ (listFoldBelow Args Q L Raw numbered extras key) →
    D B Γ (listFoldFacts Args Q L Raw numbered extras v) →
    G B Γ L (suc (v 14)) ![v 0,v 1,slotParent numbered extras (v 2) (v 3) (v 4) (v 5) (v 11)]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorListInductionTargetsV1
