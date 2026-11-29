module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! The finite-label and ω elimination rows for the frozen comparison AST,
SHA-256 2f96dac1a5d04fd7814bcfee0d84e5387aa2abc62e38624426b4e6dee2aa35d0. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (rankIsRename baseOfRename labelSucRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR mp impI hyp wk exfalso)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

section Arithmetic

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem acceptedRename {β : Type} (p : Program 2) (a b : OTerm α) (j : α → β) :
    (Accepted p a b).relabel j = Accepted p (a.relabel j) (b.relabel j) := by
  simp only [Accepted, programRename, sucRelabel, zRelabel, binaryInputsRename]

private theorem readLabels (cmp : Program 2) (x' x : OTerm α) (goal : Formula α)
    (held : Nonempty (Derivation body Γ (Accepted (compareValues cmp finiteLabelValue) x' x)))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation body Δ (unary finiteLabelValue u (x'.relabel j))) →
      Nonempty (Derivation body Δ (unary finiteLabelValue v (x.relabel j))) →
      Nonempty (Derivation body Δ (Accepted cmp u v)) →
      Nonempty (Derivation body Δ (goal.relabel j))) :
    Nonempty (Derivation body Γ goal) := by
  let ps : Fin 2 → Program 2 := ![atEndpoint finiteLabelValue 0, atEndpoint finiteLabelValue 1]
  apply programCompositionCases cmp ps (suc z) ![x',x] goal held
  intro β j ys Δ keep compared report
  have left := report 0
  have right := report 1
  simp only [binaryInputsRename] at left right
  have eq : ys = ![ys 0, ys 1] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  rw [sucRelabel, zRelabel, eq] at compared
  exact use β j Δ (ys 0) (ys 1) keep
    (atEndpointRecover finiteLabelValue 0 ![x'.relabel j, x.relabel j] (ys 0) left)
    (atEndpointRecover finiteLabelValue 1 ![x'.relabel j, x.relabel j] (ys 1) right) compared

private theorem numberedFromEarlier (x' x : OTerm α)
    (accepted : Nonempty (Derivation body Γ (Accepted labelEarlier x' x))) :
    Nonempty (Derivation body Γ (atom numberedHeader x')) := by
  have paired := conjunctReport (atEndpoint numberedHeader 0)
    (either (atEndpoint ordinaryHeader 1)
      (conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue))) x' x accepted
  exact atEndpointRecover numberedHeader 0 ![x', x] (suc z) (andL paired)

private theorem earlierFinite (n x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelEarlier x' x)))
    (bounded : Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x))) :
    Nonempty (Derivation body Γ (Accepted constructorLabel n x')) := by
  let branch := conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
  have paired := conjunctReport (atEndpoint numberedHeader 0)
    (either (atEndpoint ordinaryHeader 1) branch) x' x held
  have small := numberedFromEarlier x' x held
  apply stationaryCases (eitherReport (atEndpoint ordinaryHeader 1) branch x' x (andR paired))
  · have ord : Nonempty (Derivation body (Accepted (atEndpoint ordinaryHeader 1) x' x :: Γ)
        (atom ordinaryHeader x)) := atEndpointRecover ordinaryHeader 1 ![x', x] (suc z) hyp
    exact exfalso (noOrdinaryFiniteLabel (suc n) x ord (wk bounded))
  · have read := conjunctReport (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
      x' x (show Nonempty (Derivation body (Accepted branch x' x :: Γ) (Accepted branch x' x)) from hyp)
    have finite : Nonempty (Derivation body (Accepted branch x' x :: Γ) (atom numberedHeader x)) :=
      atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL read)
    apply readLabels ltTest x' x (Accepted constructorLabel n x') (andR read)
    intro β j Δ u v keep child source comparison
    rw [acceptedRename]
    have finite' := renamed finite j Δ keep (atomRename _ _ _)
    have small' := renamed (wk small) j Δ keep (atomRename _ _ _)
    have bound' := renamed (wk bounded) j Δ keep (by rw [acceptedRename, sucRelabel])
    have upper := strictFromLabel (suc (n.relabel j)) (x.relabel j) v finite' source bound'
    exact labelFromStrict (n.relabel j) (x'.relabel j) u small' child
      (strictWeakTrans u v (n.relabel j) (lessOfAcceptance u v comparison) upper)

private theorem equalFinite (n x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelSame x' x)))
    (bounded : Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x))) :
    Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x')) := by
  let o := conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1)
  let f := conjunction (atEndpoint numberedHeader 0)
    (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue))
  apply stationaryCases (eitherReport o f x' x held)
  · have read := conjunctReport (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1) x' x
      (show Nonempty (Derivation body (Accepted o x' x :: Γ) (Accepted o x' x)) from hyp)
    have ord := atEndpointRecover ordinaryHeader 1 ![x',x] (suc z) (andR read)
    exact exfalso (noOrdinaryFiniteLabel (suc n) x ord (wk bounded))
  · have read := conjunctReport (atEndpoint numberedHeader 0)
      (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)) x' x
      (show Nonempty (Derivation body (Accepted f x' x :: Γ) (Accepted f x' x)) from hyp)
    have more := conjunctReport (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)
      x' x (andR read)
    have child := atEndpointRecover numberedHeader 0 ![x',x] (suc z) (andL read)
    have source := atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL more)
    apply programCases finiteLabelValue ![x] (Accepted constructorLabel (suc n) x')
    intro β j Δ v keep h
    rw [inputsRename] at h
    rw [acceptedRename, sucRelabel]
    have byEquality := renamed (andR more) j Δ keep (acceptedRename _ _ _ _)
    have v' := sameCoordinate finiteLabelValue (x'.relabel j) (x.relabel j) v byEquality h
    have finite' := renamed source j Δ keep (atomRename _ _ _)
    have finiteChild := renamed child j Δ keep (atomRename _ _ _)
    have bound' := renamed (wk bounded) j Δ keep (by rw [acceptedRename, sucRelabel])
    exact labelFromStrict (suc (n.relabel j)) (x'.relabel j) v finiteChild v'
      (strictFromLabel (suc (n.relabel j)) (x.relabel j) v finite' h bound')

private theorem equalOmega (x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelSame x' x)))
    (ordinary : Nonempty (Derivation body Γ (atom ordinaryHeader x))) :
    Nonempty (Derivation body Γ (atom ordinaryHeader x')) := by
  let o := conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1)
  let f := conjunction (atEndpoint numberedHeader 0)
    (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue))
  apply stationaryCases (eitherReport o f x' x held)
  · have read := conjunctReport (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1) x' x
      (show Nonempty (Derivation body (Accepted o x' x :: Γ) (Accepted o x' x)) from hyp)
    exact atEndpointRecover ordinaryHeader 0 ![x', x] (suc z) (andL read)
  · have read := conjunctReport (atEndpoint numberedHeader 0)
      (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)) x' x
      (show Nonempty (Derivation body (Accepted f x' x :: Γ) (Accepted f x' x)) from hyp)
    have more := conjunctReport (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)
      x' x (andR read)
    have yes := atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL more)
    have no := ordinaryRejectsNumbered x (wk (g := Accepted f x' x) ordinary)
    obtain ⟨bad⟩ := valueUnique numberedHeader (suc z) z ![x] yes no
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

end Arithmetic

section Branches

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem exhaustComparison (direct : Program 3) (Q : ConstructorPrograms) (bf ef : Program 2)
    (x' x : OTerm α) (goal : Formula α)
    (hit : Nonempty (Derivation body Γ (Accepted (compareConstructors direct Q bf ef) x' x)))
    (rank : Nonempty (Derivation body (Accepted (rankEarlier Q) x' x :: Γ) goal))
    (base : Nonempty (Derivation body
      ((Accepted (rankSame Q) x' x ⊓ Accepted (multisetEarlier direct Q.base bf) x' x) :: Γ) goal))
    (label : Nonempty (Derivation body
      ((Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓ Accepted labelEarlier x' x)) :: Γ) goal))
    (extras : Nonempty (Derivation body
      ((Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓
        (Accepted labelSame x' x ⊓ Accepted (multisetEarlier direct Q.extras ef) x' x))) :: Γ) goal)) :
    Nonempty (Derivation body Γ goal) := by
  have split := exact_ConstructorComparisonCases direct Q bf ef body α Γ x' x hit
  unfold comparisonCases at split
  apply stationaryCases split rank
  let R := Accepted (rankSame Q) x' x
  let B := Accepted (multisetEarlier direct Q.base bf) x' x
  let E := Accepted (baseSame Q) x' x
  let L := Accepted labelEarlier x' x
  let X := Accepted labelSame x' x ⊓ Accepted (multisetEarlier direct Q.extras ef) x' x
  have branch : Nonempty (Derivation body ((R ⊓ (B ⊔ (E ⊓ (L ⊔ X)))) :: Γ)
      (R ⊓ (B ⊔ (E ⊓ (L ⊔ X))))) := hyp
  apply stationaryCases (andR branch)
  · exact mp (wk (wk (impI base))) (andI (wk (andL branch)) hyp)
  · have inner : Nonempty (Derivation body ((E ⊓ (L ⊔ X)) :: (R ⊓ (B ⊔ (E ⊓ (L ⊔ X)))) :: Γ)
        (E ⊓ (L ⊔ X))) := hyp
    apply stationaryCases (andR inner)
    · exact mp (wk (wk (wk (impI label))))
        (andI (wk (wk (andL branch))) (andI (wk (andL inner)) hyp))
    · exact mp (wk (wk (wk (impI extras))))
        (andI (wk (wk (andL branch))) (andI (wk (andL inner)) hyp))

end Branches

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem earlierRank (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) (rows : RankLabelRows A c P Q N)
    {α : Type} {Γ : List (Formula α)} (x' x : OTerm α) (goal : Formula α) (r : Nat)
    (held : D A.presentation c Γ (carrierOn A c x')) (head : D A.presentation c Γ (atom P.head x'))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (down : D A.presentation c Γ (Accepted (rankEarlier Q) x' x))
    (use : ∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) :
    D A.presentation c Γ goal := by
  apply rows.rankTotal α Γ x' goal held head
  intro r' _
  by_cases smaller : r' < r
  · exact use r' smaller
  · exact exfalso (rankReject Q.rank x' x r' r smaller (wk down) hyp (wk rank))

private theorem withEarlierRank (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) (N : Nat) (rows : RankLabelRows A c P Q N)
    {α : Type} {Γ : List (Formula α)} (x' x : OTerm α) (goal : Formula α) (r : Nat)
    (held : D A.presentation c Γ (carrierOn A c x')) (head : D A.presentation c Γ (atom P.head x'))
    (rank : D A.presentation c Γ (rankIs Q r x))
    (use : ∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) :
    D A.presentation c (Accepted (rankEarlier Q) x' x :: Γ) goal := by
  apply earlierRank A c P Q N rows x' x goal r (wk held) (wk head) (wk rank) hyp
  intro r' less
  obtain ⟨d⟩ := use r' less
  exact ⟨Derivation.weakening (fun f mem => by
    rcases List.mem_cons.mp mem with same | mem
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) d⟩

private theorem withEarlierBase (A : InstalledWindow S K W) (c : Nat)
    (Q : ConstructorPrograms) (fuel : Program 2) {α : Type} {Γ : List (Formula α)}
    (x' x mb : OTerm α) (goal : Formula α) (r : Nat)
    (rank : D A.presentation c Γ (rankIs Q r x))
    (base : D A.presentation c Γ (baseOf Q x mb))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mb' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) mb') →
      D A.presentation c Δ (edge A.presentation true c (mb.relabel j) mb') →
      D A.presentation c Δ (goal.relabel j)) :
    D A.presentation c
      ((Accepted (rankSame Q) x' x ⊓
        Accepted (multisetEarlier (dCore A.scalar A.path permutation) Q.base fuel) x' x) :: Γ) goal := by
  let fact := Accepted (rankSame Q) x' x ⊓
    Accepted (multisetEarlier (dCore A.scalar A.path permutation) Q.base fuel) x' x
  have branch : D A.presentation c (fact :: Γ) fact := hyp
  have same : D A.presentation c (fact :: Γ) (rankIs Q r x') :=
    sameCoordinate Q.rank x' x (numeral r) (andL branch) (wk rank)
  apply earlierCoordinate A c Q.base fuel x' x mb goal (andR branch) (wk base)
  intro β j Δ q keep read edge
  exact use β j Δ q (fun f hf => keep f (List.mem_cons_of_mem _ hf))
    (renamed same j Δ keep (rankIsRename _ _ _ _)) read edge

theorem exact_ConstructorBelowRows : ConstructorBelowRows := by
  intro S K W A c P Q N bf ef ranks labelCode omegaCode compareCode
  let d := dCore A.scalar A.path permutation
  constructor
  · intro r _ α Γ x x' mb n me goal _ _ rank base finite extras child childHead below
      goRank goBase goLabel goExtra
    have hit : D A.presentation c Γ (Accepted (compareConstructors d Q bf ef) x' x) := by
      simpa only [lexBelow, compareCode, Accepted, d] using below
    have finite' : D A.presentation c Γ (Accepted constructorLabel (suc n) x) := by
      simpa only [labelBelow, labelCode, Accepted] using finite
    apply exhaustComparison d Q bf ef x' x goal hit
    · exact withEarlierRank A c P Q N ranks x' x goal r child childHead rank goRank
    · exact withEarlierBase A c Q bf x' x mb goal r rank base goBase
    · let Φ := Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓ Accepted labelEarlier x' x)
      have h : D A.presentation c (Φ :: Γ) Φ := hyp
      have r' : D A.presentation c (Φ :: Γ) (rankIs Q r x') :=
        sameCoordinate Q.rank x' x (numeral r) (andL h) (wk rank)
      have b' : D A.presentation c (Φ :: Γ) (baseOf Q x' mb) :=
        sameCoordinate Q.base x' x mb (andL (andR h)) (wk base)
      have lab : D A.presentation c (Φ :: Γ) (labelBelow Q n x') := by
        simpa only [labelBelow, labelCode, Accepted] using
          earlierFinite n x' x (andR (andR h)) (wk finite')
      exact mp (wk (impI goLabel)) (andI r' (andI b' lab))
    · let Φ := Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓
        (Accepted labelSame x' x ⊓ Accepted (multisetEarlier d Q.extras ef) x' x))
      have h : D A.presentation c (Φ :: Γ) Φ := hyp
      have r' : D A.presentation c (Φ :: Γ) (rankIs Q r x') :=
        sameCoordinate Q.rank x' x (numeral r) (andL h) (wk rank)
      have b' : D A.presentation c (Φ :: Γ) (baseOf Q x' mb) :=
        sameCoordinate Q.base x' x mb (andL (andR h)) (wk base)
      have lab : D A.presentation c (Φ :: Γ) (labelBelow Q (suc n) x') := by
        simpa only [labelBelow, labelCode, Accepted] using
          equalFinite n x' x (andL (andR (andR h))) (wk finite')
      apply earlierCoordinate A c Q.extras ef x' x me goal (andR (andR (andR h))) (wk extras)
      intro β j Δ me' keep read edge
      exact goExtra β j Δ me' (fun f hf => keep f (List.mem_cons_of_mem _ hf))
        (renamed r' j Δ keep (rankIsRename _ _ _ _))
        (renamed b' j Δ keep (baseOfRename _ _ _ _))
        (renamed lab j Δ keep (labelSucRename _ _ _ _)) read edge
  · intro r _ α Γ x x' mb me goal _ _ rank base omega extras child childHead below
      goRank goBase goLabel goExtra
    have hit : D A.presentation c Γ (Accepted (compareConstructors d Q bf ef) x' x) := by
      simpa only [lexBelow, compareCode, Accepted, d] using below
    have omega' : D A.presentation c Γ (atom ordinaryHeader x) := by
      simpa only [omegaCode] using omega
    apply exhaustComparison d Q bf ef x' x goal hit
    · exact withEarlierRank A c P Q N ranks x' x goal r child childHead rank goRank
    · exact withEarlierBase A c Q bf x' x mb goal r rank base goBase
    · let Φ := Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓ Accepted labelEarlier x' x)
      have h : D A.presentation c (Φ :: Γ) Φ := hyp
      have r' : D A.presentation c (Φ :: Γ) (rankIs Q r x') :=
        sameCoordinate Q.rank x' x (numeral r) (andL h) (wk rank)
      have b' : D A.presentation c (Φ :: Γ) (baseOf Q x' mb) :=
        sameCoordinate Q.base x' x mb (andL (andR h)) (wk base)
      have numbered := numberedFromEarlier x' x (andR (andR h))
      apply programCases finiteLabelValue ![x'] goal
      intro β j Δ v keep value
      rw [inputsRename] at value
      have known := renamed numbered j Δ keep (atomRename _ _ _)
      have accept := labelFromStrict (suc v) (x'.relabel j) v known value ⟨equalToNext (refl v)⟩
      exact goLabel β j Δ (suc v) (fun f hf => keep f (List.mem_cons_of_mem _ hf))
        (renamed r' j Δ keep (rankIsRename _ _ _ _))
        (renamed b' j Δ keep (baseOfRename _ _ _ _))
        (by simpa only [labelBelow, labelCode, Accepted] using accept)
    · let Φ := Accepted (rankSame Q) x' x ⊓ (Accepted (baseSame Q) x' x ⊓
        (Accepted labelSame x' x ⊓ Accepted (multisetEarlier d Q.extras ef) x' x))
      have h : D A.presentation c (Φ :: Γ) Φ := hyp
      have r' : D A.presentation c (Φ :: Γ) (rankIs Q r x') :=
        sameCoordinate Q.rank x' x (numeral r) (andL h) (wk rank)
      have b' : D A.presentation c (Φ :: Γ) (baseOf Q x' mb) :=
        sameCoordinate Q.base x' x mb (andL (andR h)) (wk base)
      have lab : D A.presentation c (Φ :: Γ) (atom Q.omega x') := by
        simpa only [omegaCode] using equalOmega x' x (andL (andR (andR h))) (wk omega')
      apply earlierCoordinate A c Q.extras ef x' x me goal (andR (andR (andR h))) (wk extras)
      intro β j Δ me' keep read edge
      exact goExtra β j Δ me' (fun f hf => keep f (List.mem_cons_of_mem _ hf))
        (renamed r' j Δ keep (rankIsRename _ _ _ _))
        (renamed b' j Δ keep (baseOfRename _ _ _ _))
        (renamed lab j Δ keep (atomRename _ _ _)) read edge

#print axioms exact_ConstructorBelowRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2
