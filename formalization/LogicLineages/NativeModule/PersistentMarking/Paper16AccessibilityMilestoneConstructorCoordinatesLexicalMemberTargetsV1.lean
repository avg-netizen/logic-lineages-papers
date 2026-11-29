module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
  (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open SourceComputabilityFormulaSupportProof (existsOne)

def memberTypeBody {α : Type} (P : LexicalPrograms) (ctx member : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  lexicalReport P (ctx.relabel Sum.inl) (member.relabel Sum.inl) (.var (.inr 0))

def memberType {α : Type} (P : LexicalPrograms) (ctx member : OTerm α) : Formula α :=
  existsOne (memberTypeBody P ctx member)

def listReports {α : Type} (A : LexicalPrograms) (ctx member raw scratch types : OTerm α) :
    Formula α :=
  parserGraph (suc scratch) raw ⊓ (memberGraph scratch member ⊓ lexicalReport A ctx raw types)

def memberRow {α : Type} (P A : LexicalPrograms) (ctx member raw scratch types : OTerm α) :
    Formula α :=
  (listReports A ctx member raw scratch types).imp (memberType P ctx member)

def memberMatrix {α : Type} (P A : LexicalPrograms) (ctx member raw : OTerm α) :
    Formula (α ⊕ Fin 2) :=
  memberRow P A (ctx.relabel Sum.inl) (member.relabel Sum.inl) (raw.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1))

def membersAt {α : Type} (P A : LexicalPrograms) (ctx member raw : OTerm α) : Formula α :=
  allBlock (memberMatrix P A ctx member raw)

def memberMotive {α : Type} (P A : LexicalPrograms) (ctx member : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  membersAt P A (ctx.relabel Sum.inl) (member.relabel Sum.inl) (.var (.inr 0))

/-- An arbitrary member of the physical parsed raw argument list
inherits the original lexical term report at its own actual type. -/
def ConstructorLexicalMember : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx member raw scratch types : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (listReports A ctx member raw scratch types) → D B Γ (memberType P ctx member)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1
