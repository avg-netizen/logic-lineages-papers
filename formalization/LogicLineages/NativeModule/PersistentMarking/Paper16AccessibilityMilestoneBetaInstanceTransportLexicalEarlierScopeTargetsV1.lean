module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)

def earlierLexicalLaw {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw ctx ty : OTerm α) : Formula α :=
  (lexicalReport P ctx raw ty).imp (windowAt Q ctx ty raw)

def earlierLexicalBody {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 2) :=
  earlierLexicalLaw P Q (raw.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def earlierLexicalAt {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (earlierLexicalBody P Q raw)

def earlierLexicalPredicate {α : Type} (P : LexicalPrograms) (Q : Program 3) : Formula (α ⊕ Fin 1) :=
  earlierLexicalAt P Q (.var (.inr 0))

def earlierLexicalBelow {α : Type} (P : LexicalPrograms) (Q : Program 3) (raw : OTerm α) : Formula α :=
  below (earlierLexicalPredicate P Q) raw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierScopeTargetsV1
