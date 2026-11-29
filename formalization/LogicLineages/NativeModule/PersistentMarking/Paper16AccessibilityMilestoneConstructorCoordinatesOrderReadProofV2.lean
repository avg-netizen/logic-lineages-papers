module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRestrictedListWindowShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowNumeralGraphChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof

/-! Open coordinate reads used to establish the frozen comparison soundness
rows (order target SHA-256 2f96dac1a5d04fd7814bcfee0d84e5387aa2abc62e38624426b4e6dee2aa35d0). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalAccessibilityRulesProof (edgeIntroduction)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue valueUnique headTransport outputTransport programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanEvaluationProof (exactLessThanEvaluation)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply symm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open List.Vector
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverRestrictedListWindowShapeProof (numberedRejectOrdinaryKey)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary takeUnary inputsRename unaryRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowNumeralGraphTargets (inputs)
open NumberedWindowNumeralGraphChecks (exact_NumeralGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- Lift the selected one-address read to the same two endpoint tape. -/
theorem atEndpointValue (p : Program 1) (i : Fin 2) (xs : Fin 2 → OTerm α) (out : OTerm α)
    (h : Nonempty (Derivation body Γ (unary p out (xs i)))) :
    Nonempty (Derivation body Γ (programGraph (atEndpoint p i) out xs)) := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] h
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

theorem atEndpointRecover (p : Program 1) (i : Fin 2) (xs : Fin 2 → OTerm α) (out : OTerm α)
    (h : Nonempty (Derivation body Γ (programGraph (atEndpoint p i) out xs))) :
    Nonempty (Derivation body Γ (unary p out (xs i))) := by
  apply compositionRecover p (fun _ : Fin 1 => .projection i) out xs ![xs i] h
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

theorem compareRecover (cmp : Program 2) (p : Program 1) (x' x v' v : OTerm α)
    (test : Nonempty (Derivation body Γ (Accepted (compareValues cmp p) x' x)))
    (child : Nonempty (Derivation body Γ (unary p v' x')))
    (source : Nonempty (Derivation body Γ (unary p v x))) :
    Nonempty (Derivation body Γ (Accepted cmp v' v)) := by
  apply compositionRecover cmp ![atEndpoint p 0, atEndpoint p 1] (suc z) ![x',x] ![v',v] test
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
  · exact atEndpointValue p 0 ![x',x] v' child
  · exact atEndpointValue p 1 ![x',x] v source

theorem sameCoordinate (p : Program 1) (x' x v : OTerm α)
    (test : Nonempty (Derivation body Γ (Accepted (compareValues equalityTest p) x' x)))
    (old : Nonempty (Derivation body Γ (unary p v x))) :
    Nonempty (Derivation body Γ (unary p v x')) := by
  apply programCases p ![x']
  intro β j Δ u keep read
  rw [inputsRename] at read
  rw [unaryRename]
  have old' := moveReport j Δ keep p v x old
  have test' := renameInto test j Δ keep
  simp only [Accepted, programRename, sucRelabel, zRelabel, binaryInputsRename] at test'
  have equal := equalityOfAcceptance u (v.relabel j)
    (compareRecover equalityTest p (x'.relabel j) (x.relabel j) u (v.relabel j) test' read old')
  exact outputTransport p u (v.relabel j) ![x'.relabel j] equal read

theorem rankReject (p : Program 1) (x' x : OTerm α) (r' r : Nat) (notLess : ¬ r' < r)
    (test : Nonempty (Derivation body Γ (Accepted (compareValues ltTest p) x' x)))
    (left : Nonempty (Derivation body Γ (unary p (numeral r') x')))
    (right : Nonempty (Derivation body Γ (unary p (numeral r) x))) :
    Nonempty (Derivation body Γ (⊥ : Formula α)) := by
  have reject := exact_NumeralGraph 2 ltTest (r' ::ᵥ r ::ᵥ nil) body α Γ
  rw [exactLessThanEvaluation, if_neg notLess] at reject
  have tape : (inputs (r' ::ᵥ r ::ᵥ nil) : Fin 2 → OTerm α) = ![numeral r', numeral r] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  rw [tape] at reject
  obtain ⟨bad⟩ := valueUnique ltTest (suc z) z ![numeral r', numeral r]
    (compareRecover ltTest p x' x (numeral r') (numeral r) test left right) reject
  exact ⟨sucNeZeroApply bad⟩

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The installed checker exposes an actual J edge on the same coordinate.
The soundness implication uses the checked witness, independently of the fuel. -/
theorem earlierCoordinate (A : InstalledWindow S K W) (c : Nat) (p : Program 1) (fuel : Program 2)
    {α : Type} {Γ : List (Formula α)} (x' x m : OTerm α) (goal : Formula α)
    (test : D A.presentation c Γ (Accepted (multisetEarlier (dCore A.scalar A.path permutation) p fuel) x' x))
    (old : D A.presentation c Γ (unary p m x))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m' : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (unary p m' (x'.relabel j)) →
      D A.presentation c Δ (edge A.presentation true c (m.relabel j) m') →
      D A.presentation c Δ (goal.relabel j)) :
    D A.presentation c Γ goal := by
  let d := dCore A.scalar A.path permutation
  let xs : Fin 2 → OTerm α := ![x',x]
  let ps : Fin 3 → Program 2 := ![atEndpoint p 1, chosenWitness d p fuel, atEndpoint p 0]
  apply programCompositionCases d ps (suc z) xs goal test
  intro β j ys Δ keep check read
  have left := read 0
  have right := read 2
  simp only [xs, binaryInputsRename] at left right
  have l : D A.presentation c Δ (unary p (ys 0) (x.relabel j)) :=
    atEndpointRecover p 1 ![x'.relabel j, x.relabel j] (ys 0) left
  have r : D A.presentation c Δ (unary p (ys 2) (x'.relabel j)) :=
    atEndpointRecover p 0 ![x'.relabel j, x.relabel j] (ys 2) right
  have original := moveReport j Δ keep p m x old
  have equal := valueUnique p (ys 0) (m.relabel j) ![x.relabel j] l original
  have ys' : ys = ![ys 0, ys 1, ys 2] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i
  rw [ys', sucRelabel, zRelabel] at check
  have checked := headTransport d (suc z) (ys 0) (m.relabel j) ![ys 1, ys 2] equal check
  have accepted : D A.presentation c Δ (accepts d (m.relabel j) (ys 1) (ys 2)) := by
    unfold accepts
    unfold programGraph at checked
    exact checked
  have cert := (exact_CertificateRules A.scalar (jRaw A.scalar) A.path d true c
    (sourceBody A.presentation c) β Δ (m.relabel j) (ys 2) (ys 1)).2 accepted
  exact use β j Δ (ys 2) keep r (edgeIntroduction cert)

theorem ordinaryRejectsNumbered (x : OTerm α)
    (ordinary : Nonempty (Derivation body Γ (atom ordinaryHeader x))) :
    Nonempty (Derivation body Γ (unary numberedHeader z x)) := by
  apply programCases rawLeast ![x]
  intro β j Δ raw keep read
  rw [inputsRename] at read
  have ord := moveReport j Δ keep ordinaryHeader (suc z) x ordinary
  simp only [sucRelabel, zRelabel] at ord
  have h := takeUnary (header 4 2) rawLeast (suc z) (x.relabel j) raw ord read
  rw [unaryRename, zRelabel]
  apply exact_OpenCoverHeaderFields 4 2 body β Δ raw _ h
  intro γ k Ω fields retain len _ packed
  rcases fields with _ | ⟨head, _ | ⟨args, _ | ⟨r, rs⟩⟩⟩ <;> simp at len
  have moved := moveReport k Ω retain rawLeast raw (x.relabel j) read
  rw [unaryRename, zRelabel]
  have reject := numberedRejectOrdinaryKey (body := body) (Γ := Ω) head args
  have denied : Nonempty (Derivation body Ω (unary (header 5 5) z (raw.relabel k))) := by
    obtain ⟨packed⟩ := packed
    exact headTransport (header 5 5) z _ (raw.relabel k) Fin.elim0 ⟨symm packed⟩ reject
  exact makeUnary (header 5 5) rawLeast z ((x.relabel j).relabel k) (raw.relabel k) denied moved

theorem labelFromStrict (n x v : OTerm α)
    (finite : Nonempty (Derivation body Γ (atom numberedHeader x)))
    (value : Nonempty (Derivation body Γ (unary finiteLabelValue v x)))
    (bound : Nonempty (Derivation body Γ (ltF v n))) :
    Nonempty (Derivation body Γ (Accepted constructorLabel n x)) := by
  let ps : Fin 2 → Program 2 := ![onAddress finiteLabelValue, .projection 0]
  have gt := acceptOfLess v n bound
  have h := compositionValue ltTest ps (suc z) ![n,x] ![v,n] gt (by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) i
    · exact atEndpointValue finiteLabelValue 1 ![n,x] v value
    · exact projectionValue 0 ![n,x])
  exact successorBranchIntro (onAddress numberedHeader) (constantZero 2) finiteLabelTest
    (suc z) z ![n,x] (atEndpointValue numberedHeader 1 ![n,x] (suc z) finite) h

theorem strictFromLabel (n x v : OTerm α)
    (finite : Nonempty (Derivation body Γ (atom numberedHeader x)))
    (value : Nonempty (Derivation body Γ (unary finiteLabelValue v x)))
    (held : Nonempty (Derivation body Γ (Accepted constructorLabel n x))) :
    Nonempty (Derivation body Γ (ltF v n)) := by
  have h := successorBranchElim (onAddress numberedHeader) (constantZero 2) finiteLabelTest
    (suc z) z ![n,x] (atEndpointValue numberedHeader 1 ![n,x] (suc z) finite) held
  have cut := compositionRecover ltTest ![onAddress finiteLabelValue, .projection 0] (suc z)
    ![n,x] ![v,n] h (by
      intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) i
      · exact atEndpointValue finiteLabelValue 1 ![n,x] v value
      · exact projectionValue 0 ![n,x])
  exact lessOfAcceptance v n cut

theorem noOrdinaryFiniteLabel (n x : OTerm α)
    (ordinary : Nonempty (Derivation body Γ (atom ordinaryHeader x)))
    (finite : Nonempty (Derivation body Γ (Accepted constructorLabel n x))) :
    Nonempty (Derivation body Γ (⊥ : Formula α)) := by
  have no := ordinaryRejectsNumbered x ordinary
  have acceptsZero := zeroBranchElim (onAddress numberedHeader) (constantZero 2) finiteLabelTest
    (suc z) ![n,x] (atEndpointValue numberedHeader 1 ![n,x] z no) finite
  obtain ⟨bad⟩ := valueUnique (constantZero 2) (suc z) z ![n,x] acceptsZero (constantZeroValue ![n,x])
  exact ⟨sucNeZeroApply bad⟩

#print axioms atEndpointValue
#print axioms atEndpointRecover
#print axioms compareRecover
#print axioms sameCoordinate
#print axioms rankReject
#print axioms earlierCoordinate
#print axioms ordinaryRejectsNumbered
#print axioms labelFromStrict
#print axioms strictFromLabel
#print axioms noOrdinaryFiniteLabel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
