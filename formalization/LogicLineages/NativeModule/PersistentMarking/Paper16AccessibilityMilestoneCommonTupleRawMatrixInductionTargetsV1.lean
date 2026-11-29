module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Object witness induction. All contexts, endpoint types and actual columns
are universally quantified; the conclusion retains a genuinely fresh witness. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (existsOne)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)

def rawMatrixOutputBody {α : Type} (strict : Bool) (raw : Program 5)
    (dst ty left right : OTerm α) : Formula (α ⊕ Fin 1) :=
  rootMatrixResult strict raw (dst.relabel Sum.inl) (ty.relabel Sum.inl)
    (left.relabel Sum.inl) (.var (.inr 0)) (right.relabel Sum.inl)

def rawMatrixOutput {α : Type} (strict : Bool) (raw : Program 5)
    (dst ty left right : OTerm α) : Formula α :=
  existsOne (rawMatrixOutputBody strict raw dst ty left right)

/-- Coordinates: argument, free type, free name, depth, source context,
destination context, endpoint type, source, target, image source, image target,
destination parser. The original witness is the induction index. -/
def rawMatrixBefore {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α) : Formula α :=
  (if strict then eqn (v 0) (namedTerm 0 (v 1) (v 2)) else eqn z z) ⊓
    (unary Va (suc z) (v 0) ⊓
      (matrixContextAt C (v 0) (v 3) (v 4) (v 5) ⊓
        (parserGraph (suc (v 11)) (v 5) ⊓
          (programGraph raw (suc z) ![v 4,v 6,v 7,w,v 8] ⊓
            (windowAt Q (v 4) (v 6) (v 7) ⊓
              (matrixColumnReport true M (v 0) (v 3) (v 7) (v 9) ⊓
                (matrixColumnReport true M (v 0) (v 3) (v 8) (v 10) ⊓
                  (windowAt Q (v 5) (v 6) (v 9) ⊓ windowAt Q (v 5) (v 6) (v 10)))))))))

def rawMatrixLaw {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) (v : Fin 12 → OTerm α) : Formula α :=
  (rawMatrixBefore Va C Q M raw strict w v).imp
    (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10))

def rawMatrixBody {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) : Formula (α ⊕ Fin 12) :=
  rawMatrixLaw Va C Q M raw strict (w.relabel Sum.inl) (fun i => .var (.inr i))

def rawMatrixAt {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) : Formula α :=
  allBlock (rawMatrixBody Va C Q M raw strict w)

def rawMatrixPredicate {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) : Formula (α ⊕ Fin 1) :=
  rawMatrixAt Va C Q M raw strict (.var (.inr 0))

def rawMatrixBelow {α : Type} (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (w : OTerm α) : Formula α :=
  below (rawMatrixPredicate Va C Q M raw strict) w

def ScopedRawMatrixStep (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (w : OTerm α) (v : Fin 12 → OTerm α),
    D B Γ (rawMatrixBelow Va C Q M raw strict w) →
    D B Γ (rawMatrixBefore Va C Q M raw strict w v) →
    D B Γ (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
