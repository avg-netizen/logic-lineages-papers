module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets

/-! Compute the original exchange term and argument rows by one physical pair-rank table. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalEqualityTest (equalityTest predecessor)
open InternalLessThan (constantOne)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter goodKey rawSource rawTarget)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser scratchRow)
open NumberedWindowInternalSparsePair (pair)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open NumberedWindowExchangeAlgorithm (bits next)
open NumberedWindowExchangeAtoms (HeadPairs allowed bag)
open NumberedWindowPairAlgorithm (decode)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit priorRawRow)

def rawBagParser (i : Fin 2) : Program 2 :=
  .composition parser (fun _ : Fin 1 => .projection i)

def rawBagPayload (i : Fin 2) : Program 2 :=
  .composition predecessor (fun _ : Fin 1 => rawBagParser i)

def rawExchangeBag : Program 2 :=
  branch (rawBagParser 0) (constantZero 2)
    (branch (rawBagParser 1) (constantZero 2) (.composition permutation ![rawBagPayload 0,rawBagPayload 1]))

def literalHeadExchange (hp : HeadPairs) : Program 2 :=
  .composition (literalMember (hp.map (fun p => NumberedWindowPairAlgorithm.pair p.1 p.2)))
    (fun _ : Fin 1 => pair)

def ExchangeHeadFit (hp : HeadPairs) (H : Program 2) : Prop :=
  ∀ a b, evaluate H (a ::ᵥ b ::ᵥ nil) = (allowed hp a b).toNat

def ExchangeBagFit (B : Program 2) : Prop :=
  ∀ a b, evaluate B (a ::ᵥ b ::ᵥ nil) = (bag a b).toNat

def ExchangeSyntaxFit (terms : Bool) (V : Program 1) : Prop :=
  ∀ a, run V a = (if terms then (syntaxBits a).1 else (syntaxBits a).2).toNat

def exchangeEither (a b : Program 4) : Program 4 :=
  branch a b (constantOne 4)

def sourceField (i : Nat) : Program 4 := unaryAfter (field i) rawSource
def targetField (i : Nat) : Program 4 := unaryAfter (field i) rawTarget

def equalField (i : Nat) : Program 4 :=
  binaryAfter equalityTest (sourceField i) (targetField i)

def relatedRow (a b : Program 4) : Program 4 :=
  priorRawRow (binaryAfter pair a b)

def relatedField (terms : Bool) (i : Nat) : Program 4 :=
  unaryAfter (if terms then cellHead else cellTail) (relatedRow (sourceField i) (targetField i))

def tagAt (tag : Nat) (raw : Program 4) : Program 4 :=
  conjunction (unaryAfter cellGood raw)
    (conjunction (binaryAfter equalityTest (unaryAfter cellHead raw) (literal 4 tag))
      (branch (unaryAfter parser (unaryAfter cellTail raw)) (constantZero 4) (constantOne 4)))

def exchangeLambda : Program 4 := conjunction (equalField 0) (relatedField true 1)

def exchangeOrdinary (H : Program 2) (D : Program 1) (B : Program 2) : Program 4 :=
  exchangeEither
    (conjunction (binaryAfter H (sourceField 0) (targetField 0))
      (conjunction
        (binaryAfter equalityTest (unaryAfter D (sourceField 0)) (unaryAfter D (targetField 0)))
        (binaryAfter B (sourceField 1) (targetField 1))))
    (conjunction (equalField 0) (relatedField false 1))

def exchangeNumbered (H B : Program 2) : Program 4 :=
  conjunction (equalField 1) (conjunction (equalField 2)
    (exchangeEither
      (conjunction (binaryAfter H (sourceField 0) (targetField 0))
        (conjunction (binaryAfter B (sourceField 3) (targetField 3)) (equalField 4)))
      (conjunction (equalField 0) (exchangeEither
        (conjunction (relatedField false 3) (equalField 4))
        (conjunction (equalField 3) (relatedField false 4))))))

def exchangeAuxiliary : Program 4 :=
  conjunction (equalField 0) (conjunction (equalField 1)
    (exchangeEither (conjunction (relatedField true 2) (equalField 3))
      (conjunction (equalField 2) (relatedField true 3))))

def exchangeTermRoute : List (Nat × Program 4) → Program 4
  | [] => constantZero 4
  | (tag,atTag) :: rest =>
    branch (conjunction (tagAt tag rawSource) (tagAt tag rawTarget)) (exchangeTermRoute rest) atTag

def exchangeTermStage (H : Program 2) (D : Program 1) (B : Program 2) : Program 4 :=
  exchangeTermRoute [(2,exchangeLambda),(4,exchangeOrdinary H D B),
    (5,exchangeNumbered H B),(6,exchangeAuxiliary)]

def exchangeArgsStage : Program 4 :=
  branch (conjunction (unaryAfter cellGood rawSource) (unaryAfter cellGood rawTarget)) (constantZero 4)
    (let x := unaryAfter cellHead rawSource
     let y := unaryAfter cellHead rawTarget
     let xs := unaryAfter cellTail rawSource
     let ys := unaryAfter cellTail rawTarget
     exchangeEither
       (conjunction (unaryAfter cellHead (relatedRow x y)) (binaryAfter equalityTest xs ys))
       (conjunction (binaryAfter equalityTest x y) (unaryAfter cellTail (relatedRow xs ys))))

def exchangeStage (H : Program 2) (D : Program 1) (B : Program 2) : Program 4 :=
  branch goodKey (constantZero 4) (consOf (exchangeTermStage H D B) exchangeArgsStage)

def exchangeRow (H : Program 2) (D : Program 1) (B : Program 2) : Program 2 :=
  .composition (scratchRow (constantOne 2) (exchangeStage H D B))
    ![pair,constantZero 2,constantZero 2]

def exchangeColumn (terms : Bool) (V : Program 1) (H : Program 2) (D : Program 1) (B : Program 2) :
    Program 2 :=
  conjunction (.composition V (fun _ : Fin 1 => .projection 0))
    (conjunction (.composition V (fun _ : Fin 1 => .projection 1))
      (.composition (if terms then cellHead else cellTail) (fun _ : Fin 1 => exchangeRow H D B)))

def exchangeCode (hp : HeadPairs) (key : Nat) : Nat :=
  match decode key with
  | none => 0
  | some _ =>
    let r := next hp (NumberedWindowExchangeAlgorithm.table hp key) key
    NumberedWindowPairAlgorithm.pair r.1.toNat r.2.toNat + 1

def ExchangeStepFit : Prop :=
  ∀ (hp : HeadPairs) (H : Program 2) (D : Program 1) (B : Program 2),
    ExchangeHeadFit hp H → DeclarationTypeFit D → ExchangeBagFit B →
    ∀ (prior old : Nat),
      (∀ child, child < prior+1 →
        evaluate InternalRawListRecursion.lookup ((prior-child) ::ᵥ old ::ᵥ nil) = exchangeCode hp child) →
      evaluate (exchangeStage H D B) (prior ::ᵥ old ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) = exchangeCode hp (prior+1)

def ExchangeColumnsFit : Prop :=
  ∀ (H : Program 2) (D : Program 1) (s : Settings) (terms : Bool) (V : Program 1),
    ExchangeHeadFit s.equivalentHeads H → DeclarationTypeFit D → ExchangeSyntaxFit terms V →
    ∀ a b, evaluate (exchangeColumn terms V H D rawExchangeBag) (a ::ᵥ b ::ᵥ nil) =
      (if terms then (bits s.equivalentHeads a b).1 else (bits s.equivalentHeads a b).2).toNat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
