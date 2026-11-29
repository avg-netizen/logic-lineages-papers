module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneStructuralStackPrefixCasesTargetsV1 (PositivePrefixRelation)

def lexicalSlotAt {α : Type} (i ctx ty : OTerm α) : Formula α :=
  programGraph slotCheck (suc z) ![i,ctx,ty]

def lexicalPrefixOrder {α : Type} (shift : Bool) (cutoff index : OTerm α) : Formula α :=
  if shift then ltF cutoff (suc index) else ltF index cutoff

def lexicalShiftIndex {α : Type} (shift : Bool) (index amount : OTerm α) : OTerm α :=
  if shift then OrdinaryArithmetic.addTerm index amount else index

def lexicalPrefixSlotImage {α : Type} (R : Program 2) (shift : Bool)
    (cutoff input src dst index ty : OTerm α) : Formula α :=
  (matrixContextAt (prefixContext R) input cutoff src dst ⊓
    (lexicalPrefixOrder shift cutoff index ⊓ lexicalSlotAt index src ty)).imp
    (lexicalSlotAt (lexicalShiftIndex shift index input) dst ty)

def lexicalPrefixSlotBody {α : Type} (R : Program 2) (shift : Bool) (cutoff : OTerm α) :
    Formula (α ⊕ Fin 5) :=
  lexicalPrefixSlotImage R shift (cutoff.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3)) (.var (.inr 4))

def lexicalPrefixSlotAt {α : Type} (R : Program 2) (shift : Bool) (cutoff : OTerm α) : Formula α :=
  allBlock (lexicalPrefixSlotBody R shift cutoff)

def OpenLexicalExposedTailSlots (R : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount src dst index ty : OTerm α),
    D B Γ (programGraph R (suc z) ![amount,rawCons src dst]) →
    D B Γ (lexicalSlotAt index src ty) →
    D B Γ (lexicalSlotAt (OrdinaryArithmetic.addTerm index amount) dst ty)

def OpenLexicalProtectedPrefixSlot (R : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input cutoff src dst index ty : OTerm α),
    D B Γ (matrixContextAt (prefixContext R) input cutoff src dst) →
    D B Γ (ltF index cutoff) →
    D B Γ (lexicalSlotAt index src ty) →
    D B Γ (lexicalSlotAt index dst ty)

def OpenLexicalExposedPrefixSlot (R : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount cutoff src dst index ty : OTerm α),
    D B Γ (matrixContextAt (prefixContext R) amount cutoff src dst) →
    D B Γ (ltF cutoff (suc index)) →
    D B Γ (lexicalSlotAt index src ty) →
    D B Γ (lexicalSlotAt (OrdinaryArithmetic.addTerm index amount) dst ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
