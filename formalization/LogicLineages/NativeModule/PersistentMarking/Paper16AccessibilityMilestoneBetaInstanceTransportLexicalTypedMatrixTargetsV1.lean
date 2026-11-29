module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def matrixContextAt {α : Type} (C : Program 4) (input depth src dst : OTerm α) : Formula α :=
  programGraph C (suc z) ![input,depth,src,dst]

def matrixLexicalPrograms (s : Settings) (F Decl DA R TV HV : Program 1) (term : Bool) : LexicalPrograms :=
  if term then typedTermPrograms s F Decl DA R TV HV
  else typedArgsPrograms s F Decl DA R TV HV

def lexicalMatrixImage {α : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw input depth src dst ty parsed out : OTerm α) : Formula α :=
  (matrixContextAt C input depth src dst ⊓
    (parserGraph (suc parsed) dst ⊓
      (lexicalReport P src raw ty ⊓ matrixColumnReport term G input depth raw out))).imp
    (lexicalReport P dst out ty)

def lexicalMatrixBody {α : Type} (P : LexicalPrograms) (C : Program 4) (G : Program 3)
    (term : Bool) (raw : OTerm α) : Formula (α ⊕ Fin 7) :=
  lexicalMatrixImage P C G term (raw.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (.var (.inr 4)) (.var (.inr 5)) (.var (.inr 6))

def lexicalMatrixAt {α : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (lexicalMatrixBody (matrixLexicalPrograms s F Decl DA R TV HV true) C G true raw) ⊓
    allBlock (lexicalMatrixBody (matrixLexicalPrograms s F Decl DA R TV HV false) C G false raw)

def lexicalMatrixPredicate {α : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) : Formula (α ⊕ Fin 1) :=
  lexicalMatrixAt s F Decl DA R TV HV C G (.var (.inr 0))

def lexicalMatrixBelow {α : Type} (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (raw : OTerm α) : Formula α :=
  below (lexicalMatrixPredicate s F Decl DA R TV HV C G) raw

def OpenLexicalMatrixContextPush (C : Program 4) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst dom : OTerm α),
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (matrixContextAt C input (suc depth) (rawCons dom src) (rawCons dom dst))

def OpenLexicalMatrixBoundPolicy (P : LexicalPrograms) (C : Program 4) (G : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst ty index parsed out : OTerm α),
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src (namedTerm 1 ty index) ty) →
    D B Γ (matrixColumnReport true G input depth (namedTerm 1 ty index) out) →
    D B Γ (lexicalReport P dst out ty)

def OpenLexicalTypedMatrix : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3),
    OpenLexicalMatrixContextPush C →
    OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV) C G →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
      D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
