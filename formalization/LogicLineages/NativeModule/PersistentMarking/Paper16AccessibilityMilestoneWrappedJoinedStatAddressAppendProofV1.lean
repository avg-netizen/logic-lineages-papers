module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPrependAppendProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof

/-! Frozen target SHA-256 14e4429aa0be17fdd25fcd988b66e61b93129838cf6e3fd49fb8c9bb45c19f63. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroValue appendZeroRecover consForward)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z zRelabel bindEmbedding liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots prependSlot)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp wk mp impI)
open Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsProofV1 (exact_OpenAddressSlotsCons exact_AddressSlotsNilRead)
open Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPrependAppendProofV1 (exact_PrependSlotCommutesAppend)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} {L : Program 3} {types : List Nat}

private theorem binaryTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem clauseSubst {β : Type} (left right ctx r joint a b : OTerm α) (ts : α → OTerm β) :
    (addressAppendClause L types left right ctx r joint a b).subst (fun x => emb (ts x)) =
      addressAppendClause L types (left.subst ts) (right.subst ts) (ctx.subst ts)
        (r.subst ts) (joint.subst ts) (a.subst ts) (b.subst ts) := by
  simp only [addressAppendClause,appendGraph,← binaryTape,impSubst,conjunctionSubst,graph2,
    programSubst,consTermSubst,emptySubst]

private theorem atSubst {β : Type} (left right ctx r : OTerm α) (ts : α → OTerm β) :
    (addressAppendAt L types left right ctx r).subst (fun x => emb (ts x)) =
      addressAppendAt L types (left.subst ts) (right.subst ts) (ctx.subst ts) (r.subst ts) := by
  unfold addressAppendAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [addressAppendMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename {β : Type} (left right ctx r : OTerm α) (j : α → β) :
    (addressAppendAt L types left right ctx r).relabel j =
      addressAppendAt L types (left.relabel j) (right.relabel j) (ctx.relabel j) (r.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (addressAppendAt L types left right ctx r).subst (fun x => emb (.var (j x))) = _
  simp only [atSubst,← termRelabelAsSubst]

private theorem codeEq (left right ctx r : OTerm α) :
    atCode (addressAppendMotive L types right ctx r) left = addressAppendAt L types left right ctx r := by
  rw [atCode,instantiate,bindEmbedding]
  change (addressAppendAt L types (.var (.inr 0)) (right.relabel Sum.inl) (ctx.relabel Sum.inl)
    (r.relabel Sum.inl)).subst _ = _
  rw [atSubst]
  simp only [liftBind,varBind]

private theorem indexEq (right ctx r : OTerm α) (i : Fin 3) :
    atIndex (addressAppendMotive L types right ctx r) i =
      addressAppendAt L types (.var (.inr i)) (right.relabel Sum.inl) (ctx.relabel Sum.inl) (r.relabel Sum.inl) := by
  unfold atIndex
  change (addressAppendAt L types (.var (.inr 0)) (right.relabel Sum.inl) (ctx.relabel Sum.inl)
    (r.relabel Sum.inl)).relabel _ = _
  rw [atRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem clauseAt (left right ctx r : OTerm α) (v : Fin 3 → OTerm α)
    (held : D B Γ (addressAppendAt L types left right ctx r)) :
    D B Γ (addressAppendClause L types left right ctx r (v 0) (v 1) (v 2)) := by
  obtain ⟨d⟩ := elimination B α 3 Γ (addressAppendMatrix L types left right ctx r) (fun i => emb (v i)) held
  have embed : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var v x)) := by
    funext x
    cases x <;> rfl
  rw [embed] at d
  simpa only [addressAppendMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
    using (show D B Γ _ from ⟨d⟩)

private theorem applyAt (left right ctx r joint a b : OTerm α)
    (held : D B Γ (addressAppendAt L types left right ctx r))
    (appended : D B Γ (appendGraph joint left right))
    (mapLeft : D B Γ (graph2 (addressSlots L types) a left ctx))
    (mapJoined : D B Γ (graph2 (addressSlots L types) b joint ctx)) :
    D B Γ (appendGraph b a r) := by
  have rule := clauseAt left right ctx r ![joint,a,b] held
  exact mp rule (andI appended (andI mapLeft mapJoined))

private theorem graphAsLiteral (p : Program 2) (out a b : OTerm α) :
    graph2 p out a b = programGraph p out ![a,b] := by
  change programGraph p out (Fin.cons a (Fin.cons b Fin.elim0)) = _
  rw [binaryTape]

private theorem nilRow (right ctx r joint a b : OTerm α)
    (appended : D B Γ (appendGraph joint z right))
    (mapLeft : D B Γ (graph2 (addressSlots L types) a z ctx))
    (mapRight : D B Γ (graph2 (addressSlots L types) r right ctx))
    (mapJoined : D B Γ (graph2 (addressSlots L types) b joint ctx)) :
    D B Γ (appendGraph b a r) := by
  let M := addressSlots L types
  have eqJoint := appendZeroRecover joint right (by
    simpa only [appendGraph,graphAsLiteral] using appended)
  have eqLeft := exact_AddressSlotsNilRead L types B α Γ ctx a
    (by simpa only [graphAsLiteral] using mapLeft)
  have retaped := inputsTransport M b ![joint,ctx] ![right,ctx]
    (fun i => Fin.cases eqJoint (Fin.cases ⟨refl ctx⟩ (fun j => Fin.elim0 j)) i)
    (by simpa only [graphAsLiteral] using mapJoined)
  have eqRight := ID1Completion.InternalControlGraphSupportProof.valueUnique M b r ![right,ctx] retaped
    (by simpa only [graphAsLiteral] using mapRight)
  have nilAppend : D B Γ (appendGraph r z r) := by
    simpa only [appendGraph,graphAsLiteral] using (appendZeroValue (body := B) (Gamma := Γ) r)
  have retapedAppend := inputsTransport append r ![z,r] ![a,r]
    (fun i => Fin.cases (eqLeft.map symm) (Fin.cases ⟨refl r⟩ (fun j => Fin.elim0 j)) i) nilAppend
  exact outputTransport append r b ![a,r] (eqRight.map symm) retapedAppend

set_option maxHeartbeats 780000 in
private theorem consRow (left right ctx r joint a b seed tail : OTerm α)
    (cell : D B Γ (consGraph left seed tail))
    (law : D B Γ (addressAppendAt L types tail right ctx r))
    (appended : D B Γ (appendGraph joint left right))
    (mapLeft : D B Γ (graph2 (addressSlots L types) a left ctx))
    (mapJoined : D B Γ (graph2 (addressSlots L types) b joint ctx)) :
    D B Γ (appendGraph b a r) := by
  let M := addressSlots L types
  let goal := appendGraph b a r
  apply programCases append ![tail,right] goal
  intro β j Δ jointTail keep tailRead
  rw [binaryInputsRename] at tailRead
  have leftCell := renameInto cell j Δ keep
  rw [consGraphRename] at leftCell
  have app := renameInto appended j Δ keep
  rw [appendRename] at app
  have jointCell := consForward (left.relabel j) (seed.relabel j) (tail.relabel j)
    (right.relabel j) jointTail (joint.relabel j) leftCell
    (by simpa only [graphAsLiteral] using tailRead) (by simpa only [graphAsLiteral] using app)
  have aRun := renameInto mapLeft j Δ keep
  have bRun := renameInto mapJoined j Δ keep
  rw [graph2Rename,graphAsLiteral] at aRun bRun
  change D B Δ ((appendGraph b a r).relabel j)
  rw [appendRename]
  apply exact_OpenAddressSlotsCons L types B β Δ (left.relabel j) (seed.relabel j) (tail.relabel j)
    (ctx.relabel j) (a.relabel j) _ leftCell aRun
  intro γ k Ω tailMap stay tailMapped prepA
  rw [appendRename]
  have jCell := renameInto jointCell k Ω stay
  rw [consGraphRename] at jCell
  have bNow := renameInto bRun k Ω stay
  simp only [programRename,binaryInputsRename] at bNow
  apply exact_OpenAddressSlotsCons L types B γ Ω ((joint.relabel j).relabel k) ((seed.relabel j).relabel k)
    (jointTail.relabel k) ((ctx.relabel j).relabel k) ((b.relabel j).relabel k) _ jCell bNow
  intro δ m Ξ joinedMap retain jointMapped prepB
  rw [appendRename]
  have rule := renameInto (renameInto (renameInto law j Δ keep) k Ω stay) m Ξ retain
  simp only [atRename] at rule
  have joinedRaw := renameInto (renameInto tailRead k Ω stay) m Ξ retain
  simp only [programRename,binaryInputsRename] at joinedRaw
  have mapped := renameInto tailMapped m Ξ retain
  simp only [programRename,binaryInputsRename] at mapped
  have leftPrep := renameInto prepA m Ξ retain
  simp only [programRename,tripleInputsRename] at leftPrep
  have appendMapped := applyAt (((tail.relabel j).relabel k).relabel m)
    (((right.relabel j).relabel k).relabel m) (((ctx.relabel j).relabel k).relabel m)
    (((r.relabel j).relabel k).relabel m) ((jointTail.relabel k).relabel m) (tailMap.relabel m)
    joinedMap rule joinedRaw (by simpa only [graphAsLiteral] using mapped)
    (by simpa only [graphAsLiteral] using jointMapped)
  exact exact_PrependSlotCommutesAppend L types B δ Ξ (((ctx.relabel j).relabel k).relabel m)
    (((seed.relabel j).relabel k).relabel m) (tailMap.relabel m) (((r.relabel j).relabel k).relabel m)
    joinedMap (((a.relabel j).relabel k).relabel m) (((b.relabel j).relabel k).relabel m)
    appendMapped leftPrep prepB

private theorem zeroIndented (right ctx r : OTerm α)
    (rightRun : D B Γ (graph2 (addressSlots L types) r right ctx)) :
    D B Γ (addressAppendAt L types z right ctx r) := by
  apply introduction B α 3 Γ (addressAppendMatrix L types z right ctx r)
  let j : α → α ⊕ Fin 3 := Sum.inl
  let u : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  let Δ := Γ.map (fun f => f.relabel j)
  have carried := renameInto rightRun j Δ (fun f hp => List.mem_map.mpr ⟨f,hp,rfl⟩)
  rw [graph2Rename] at carried
  change D B Δ (addressAppendClause L types (z.relabel j)
    (right.relabel j) (ctx.relabel j) (r.relabel j) (u 0) (u 1) (u 2))
  rw [zRelabel]
  let F := appendGraph (u 0) z (right.relabel j) ⊓
    (graph2 (addressSlots L types) (u 1) z (ctx.relabel j) ⊓
      graph2 (addressSlots L types) (u 2) (u 0) (ctx.relabel j))
  have own : D B (F :: Δ) F := hyp
  exact impI (nilRow (right.relabel j) (ctx.relabel j) (r.relabel j) (u 0) (u 1) (u 2)
    (andL own) (andL (andR own)) (wk carried) (andR (andR own)))

private theorem stepIndented (right ctx r : OTerm α) :
    D B Γ (constructors (addressAppendMotive L types right ctx r)) := by
  apply introduction B α 3 Γ (constructorBody (addressAppendMotive L types right ctx r))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let u : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  let Δ := Γ.map (fun f => f.relabel j)
  let C := consGraph (u 0) (u 1) (u 2)
  change D B Δ (C.imp ((atIndex (addressAppendMotive L types right ctx r) 2).imp
    (atIndex (addressAppendMotive L types right ctx r) 0)))
  simp only [indexEq]
  let I := addressAppendAt L types (u 2) (right.relabel j) (ctx.relabel j) (r.relabel j)
  apply impI
  apply impI
  apply introduction B (α ⊕ Fin 3) 3 (I :: C :: Δ)
    (addressAppendMatrix L types (u 0) (right.relabel j) (ctx.relabel j) (r.relabel j))
  let k : (α ⊕ Fin 3) → (α ⊕ Fin 3) ⊕ Fin 3 := Sum.inl
  let v : Fin 3 → OTerm ((α ⊕ Fin 3) ⊕ Fin 3) := fun i => .var (.inr i)
  let Ω := (I :: C :: Δ).map (fun f => f.relabel k)
  let left := (u 0).relabel k
  let seed := (u 1).relabel k
  let tail := (u 2).relabel k
  let s := (right.relabel j).relabel k
  let t := (ctx.relabel j).relabel k
  let r' := (r.relabel j).relabel k
  let H := appendGraph (v 0) left s ⊓
    (graph2 (addressSlots L types) (v 1) left t ⊓ graph2 (addressSlots L types) (v 2) (v 0) t)
  have keptCell : D B Ω (C.relabel k) := ⟨Derivation.hypothesis (by simp [Ω])⟩
  have keptLaw : D B Ω (I.relabel k) := ⟨Derivation.hypothesis (by simp [Ω])⟩
  simp only [C,consGraphRename] at keptCell
  simp only [I,atRename] at keptLaw
  have own : D B (H :: Ω) H := hyp
  exact impI (consRow left s t r' (v 0) (v 1) (v 2) seed tail (wk keptCell) (wk keptLaw)
    (andL own) (andL (andR own)) (andR (andR own)))

theorem exact_AddressSlotsCommuteAppend : AddressSlotsCommuteAppend := by
  intro L types B α Γ left right ctx joint a r b appended leftRun rightRun joinedRun
  have base := zeroIndented right ctx r rightRun
  have step := stepIndented (B := B) (Γ := Γ) (L := L) (types := types) right ctx r
  have atZero : D B Γ (atCode (addressAppendMotive L types right ctx r) z) := by
    rw [codeEq]
    exact base
  have law := actualOriginalListInductionAtCode B α Γ (addressAppendMotive L types right ctx r) left
    (andI atZero step)
  rw [codeEq] at law
  exact applyAt left right ctx r joint a b law appended leftRun joinedRun

#print axioms exact_AddressSlotsCommuteAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1
