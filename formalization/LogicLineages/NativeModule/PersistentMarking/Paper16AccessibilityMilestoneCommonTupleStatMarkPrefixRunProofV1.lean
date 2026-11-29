module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The unchanged original iterator reaches the real common terminal pair
at actual prefix length plus arbitrary surplus fuel. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkPrefixRunProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalAdditionLawsProof (add leftSuccessor)
open ID1Completion.InternalOriginalOrderProof (congAddRight)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTickIterationProof (shiftLate)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate statPeelStateStep)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
  (statLambdaWrapRename exact_StatLambdaWrapRows exact_OpenStatLambdaWrapCons)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroRowsProofV1
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1 (exact_OpenPoolLengthCons)
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem oneTape {T : Type} (a : T) :
    (Fin.cons a Fin.elim0 : Fin 1 → T) = ![a] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl
private theorem lambdaEqRename {α β : Type} (q d a : OTerm α) (j : α → β) :
    (eqn q (rawLambdaTerm d a)).relabel j =
      eqn (q.relabel j) (rawLambdaTerm (d.relabel j) (a.relabel j)) := by
  simp only [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel,rawLambdaTerm,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.packedBodyRename,
    ID1Completion.GuardedSourceSyntaxProof.numeralRename,List.map_cons,List.map_nil]
private theorem consTape {T : Type} (a b : T) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → T) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
private theorem andBoth {p q : Formula α} (a : D B Γ p) (b : D B Γ q) : D B Γ (p ⊓ q) :=
  ⟨Derivation.conjunctionIntroduction a.some b.some⟩
private theorem retapeCell (out a b x y : OTerm α) (cell : D B Γ (consGraph out a b))
    (left : D B Γ (eqn a x)) (right : D B Γ (eqn b y)) : D B Γ (consGraph out x y) := by
  change D B Γ (programGraph consCode out (Fin.cons x (Fin.cons y Fin.elim0)))
  rw [consTape]
  apply inputsTransport consCode out ![a,b] ![x,y] _ (by simpa only [consGraph,consTape] using cell)
  exact fun i => Fin.cases left (Fin.cases right (fun k => Fin.elim0 k)) i

private theorem useRun (Decl : Program 1) (bs : OTerm α) (v : Fin 8 → OTerm α)
    (row : D B Γ (runRow Decl bs)) (facts : D B Γ (runPremises Decl bs v)) :
    D B Γ (programGraph statPeelIterate (v 7) ![add (v 4) (v 5),v 6]) :=
  ⟨Derivation.implicationElimination (runRowUse Decl bs v row).some facts.some⟩

private theorem baseRow (Decl : Program 1) : D B Γ (runRow Decl z) := by
  apply runRowIntro Decl z
  intro β j Δ v keep
  rw [zRelabel]
  let H := runPremises Decl z v
  have held : D B (H :: Δ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have q := andL held
  have r := andL (andR held)
  have atom := andL (andR (andR (andR held)))
  have cells := andL (andR (andR (andR (andR held))))
  have stop := andR (andR (andR (andR (andR held))))
  have nilQ := (exact_StatLambdaWrapRows B β (H :: Δ)).1 (v 2)
  have nilR := (exact_StatLambdaWrapRows B β (H :: Δ)).1 (v 3)
  have eqQ := valueUnique _ (v 0) (v 2) _ q nilQ
  have eqR := valueUnique _ (v 1) (v 3) _ r nilR
  have same : D B (H :: Δ) (eqn (v 6) (v 7)) := valueUnique consCode (v 6) (v 7)
    ![v 2,v 3] (by simpa only [consGraph,consTape] using retapeCell _ _ _ _ _ cells eqQ eqR)
    (by simpa only [consGraph,consTape] using stop)
  have fixed := exact_OpenStatPeelTerminalFixed Decl B β (H :: Δ) (v 2) (v 3) (v 7)
    (add (v 4) (v 5)) atom stop
  have done : D B (H :: Δ) (programGraph statPeelIterate (v 7) ![add (v 4) (v 5),v 6]) := by
    apply inputsTransport statPeelIterate (v 7) ![add (v 4) (v 5),v 7] ![add (v 4) (v 5),v 6] _ fixed
    exact fun i => Fin.cases ⟨refl _⟩ (Fin.cases (same.map symm) (fun k => Fin.elim0 k)) i
  exact ⟨Derivation.implicationIntroduction done.some⟩

private theorem consRunKnown (Decl : Program 1) (d tail qa rb a b nt extra start stop : OTerm α)
    (prior : D B Γ (runRow Decl tail))
    (qwrap : D B Γ (statLambdaWrapGraph qa tail a)) (rwrap : D B Γ (statLambdaWrapGraph rb tail b))
    (count : D B Γ (unary poolLength nt tail)) (atom : D B Γ (statTerminalPair Decl a b))
    (cells : D B Γ (consGraph start (rawLambdaTerm d qa) (rawLambdaTerm d rb)))
    (terminal : D B Γ (consGraph stop a b)) :
    D B Γ (programGraph statPeelIterate stop ![suc (add nt extra),start]) := by
  apply programCases consCode ![qa,rb] _
  intro β j Δ next keep made
  rw [binaryInputsRename] at made
  have nextCell : D B Δ (consGraph next (qa.relabel j) (rb.relabel j)) :=
    by simpa only [consGraph,consTape] using made
  have p := renameInto prior j Δ keep
  rw [runRowRename] at p
  have q := renameInto qwrap j Δ keep
  have r := renameInto rwrap j Δ keep
  rw [statLambdaWrapRename] at q r
  have n := renameInto count j Δ keep
  rw [unaryRename] at n
  have t := renameInto atom j Δ keep
  rw [terminalRename] at t
  have endCell := renameInto terminal j Δ keep
  rw [consGraphRename] at endCell
  let v : Fin 8 → OTerm β := ![qa.relabel j,rb.relabel j,a.relabel j,b.relabel j,
    nt.relabel j,extra.relabel j,next,stop.relabel j]
  have child := useRun Decl (tail.relabel j) v p
    (andBoth q (andBoth r (andBoth n (andBoth t (andBoth nextCell endCell)))))
  have c := renameInto cells j Δ keep
  rw [consGraphRename] at c
  have advance := exact_OpenStatPeelMatchedIntro B β Δ (d.relabel j) (qa.relabel j) (rb.relabel j)
    (start.relabel j) next (by simpa only [rawLambdaTerm,
      NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename,
      NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.packedBodyRename,
      ID1Completion.GuardedSourceSyntaxProof.numeralRename,List.map_cons,List.map_nil] using c) nextCell
  change D B Δ (programGraph statPeelIterate (stop.relabel j)
    ![add (nt.relabel j) (extra.relabel j),next]) at child
  rw [statPeelIterateEq] at child
  rw [programRename,binaryInputsRename,sucRelabel,addRelabel,statPeelIterateEq]
  exact shiftLate statPeelStateStep (start.relabel j) next (add (nt.relabel j) (extra.relabel j))
    (stop.relabel j) advance child

private theorem consRow (Decl : Program 1) (code d tail : OTerm α)
    (cell : D B Γ (consGraph code d tail)) (prior : D B Γ (runRow Decl tail)) :
    D B Γ (runRow Decl code) := by
  apply runRowIntro Decl code
  intro β j Δ v keep
  let H := runPremises Decl (code.relabel j) v
  have held : D B (H :: Δ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have c := addOne H (renameInto cell j Δ keep)
  rw [consGraphRename] at c
  have p := addOne H (renameInto prior j Δ keep)
  rw [runRowRename] at p
  have result : D B (H :: Δ) (programGraph statPeelIterate (v 7) ![add (v 4) (v 5),v 6]) := by
    apply exact_OpenStatLambdaWrapCons B β (H :: Δ) (code.relabel j) (d.relabel j) (tail.relabel j)
      (v 2) (v 0) _ c (andL held)
    intro γ k Ω qa stay qwrap qeq
    have h := renameInto held k Ω stay
    change D B Ω ((runPremises Decl (code.relabel j) v).relabel k) at h
    rw [runPremisesRename] at h
    have hq := andL h
    have hr := andL (andR h)
    have c' := renameInto c k Ω stay
    rw [consGraphRename] at c'
    apply exact_OpenStatLambdaWrapCons B γ Ω ((code.relabel j).relabel k) ((d.relabel j).relabel k)
      ((tail.relabel j).relabel k) ((v 3).relabel k) ((v 1).relabel k) _ c' hr
    intro δ m Ξ rb retain rwrap req
    apply programCases poolLength ![((tail.relabel j).relabel k).relabel m] _
    intro ε n Θ nt preserve counted
    simp only [NumberedWindowInternalSparseDecodeSyntaxProof.unaryInputsRename] at counted
    let ren := n ∘ m
    have move {f : Formula γ} (proof : D B Ω f) : D B Θ (f.relabel ren) := by
      simpa only [ren,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
        using renameInto (renameInto proof m Ξ retain) n Θ preserve
    have h' := move h
    rw [runPremisesRename] at h'
    have c'' := move c'
    rw [consGraphRename] at c''
    have pp := move (renameInto p k Ω stay)
    rw [runRowRename,runRowRename] at pp
    have qw := move qwrap
    rw [statLambdaWrapRename] at qw
    have rw' := renameInto rwrap n Θ preserve
    rw [statLambdaWrapRename] at rw'
    have sourceCount := andL (andR (andR h'))
    have atom := andL (andR (andR (andR h')))
    have startCell := andL (andR (andR (andR (andR h'))))
    have endCell := andR (andR (andR (andR (andR h'))))
    have qshape := move qeq
    have rshape := renameInto req n Θ preserve
    have countAt : D B Θ (unary poolLength nt (((tail.relabel j).relabel k).relabel ren)) := by
      simpa only [unary,ren,Term.relabel_relabel,Function.comp_assoc,oneTape] using counted
    have rAt : D B Θ (statLambdaWrapGraph (rb.relabel n) (((tail.relabel j).relabel k).relabel ren)
        (((v 3).relabel k).relabel ren)) := by
      simpa only [ren,Term.relabel_relabel,Function.comp_assoc] using rw'
    simp only [lambdaEqRename] at qshape rshape
    have rshapeAt : D B Θ (eqn (((v 1).relabel k).relabel ren)
        (rawLambdaTerm (((d.relabel j).relabel k).relabel ren) (rb.relabel n))) := by
      simpa only [ren,Term.relabel_relabel,Function.comp_assoc] using rshape
    have born := exact_OpenPoolLengthCons B ε Θ _ _ _ nt c'' countAt
    have eqCount := valueUnique poolLength _ (suc nt) _ sourceCount born
    have walked := consRunKnown Decl (((d.relabel j).relabel k).relabel ren)
      (((tail.relabel j).relabel k).relabel ren) (qa.relabel ren) (rb.relabel n)
      (((v 2).relabel k).relabel ren) (((v 3).relabel k).relabel ren) nt
      (((v 5).relabel k).relabel ren) (((v 6).relabel k).relabel ren) (((v 7).relabel k).relabel ren)
      pp qw rAt countAt atom (retapeCell _ _ _ _ _ startCell qshape rshapeAt) endCell
    have fuelEq : D B Θ (eqn (add (((v 4).relabel k).relabel ren) (((v 5).relabel k).relabel ren))
        (suc (add nt (((v 5).relabel k).relabel ren)))) :=
      ⟨trans (congAddRight _ eqCount.some) (leftSuccessor nt _)⟩
    have done : D B Θ (programGraph statPeelIterate (((v 7).relabel k).relabel ren)
        ![add (((v 4).relabel k).relabel ren) (((v 5).relabel k).relabel ren),
          ((v 6).relabel k).relabel ren]) := by
      apply inputsTransport statPeelIterate _ ![suc (add nt (((v 5).relabel k).relabel ren)),
        ((v 6).relabel k).relabel ren] _ _ walked
      exact fun i => Fin.cases (fuelEq.map symm) (Fin.cases ⟨refl _⟩ (fun z => Fin.elim0 z)) i
    simpa only [programRename,binaryInputsRename,addRelabel,ren,Term.relabel_relabel,Function.comp_assoc] using done
  exact ⟨Derivation.implicationIntroduction result.some⟩

private theorem constructorsAt (Decl : Program 1) : D B Γ (constructors (runMotive (α:=α) Decl)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (runMotive Decl))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph code d tail
  let R := runRow Decl tail
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((ID1Completion.InternalListInduction.atIndex (runMotive Decl) 2).imp
      (ID1Completion.InternalListInduction.atIndex (runMotive Decl) 0)))
  simp only [runMotiveIndex]
  have done := consRow (B:=B) (Γ:=Δ) Decl code d tail
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done.some)⟩

set_option maxHeartbeats 1200000 in
theorem exact_OpenStatPeelPrefixRunExtra : OpenStatPeelPrefixRunExtra := by
  intro Decl B α Γ binders q r a b count extra start stop qwrap rwrap counted atom cells terminal
  have base : D B Γ (ID1Completion.InternalListInduction.atCode (runMotive Decl) z) := by
    rw [runMotiveCode]
    exact baseRow Decl
  have rules : D B Γ (premises (runMotive Decl)) := andBoth base (constructorsAt Decl)
  have all := actualOriginalListInductionAtCode B α Γ (runMotive Decl) binders rules
  rw [runMotiveCode] at all
  exact useRun Decl binders ![q,r,a,b,count,extra,start,stop] all
    (andBoth qwrap (andBoth rwrap (andBoth counted (andBoth atom (andBoth cells terminal)))))
#print axioms exact_OpenStatPeelPrefixRunExtra
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkPrefixRunProofV1
