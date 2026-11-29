module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaExtensionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename graph3Rename)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroValue appendZeroRecover consForward consBackward)
open ID1Completion.InternalBetaExtensionSyntaxProof (impRename)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalListInductionSyntaxProof (allBlockRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z zRelabel bindEmbedding liftBind varBind)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
  (exact_ScratchMapNilRead exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem clauseSubst {β : Type} (F : Program 3) (a b x d r u l o : OTerm α) (ts : α → OTerm β) :
    (mapAppendClause F a b x d r u l o).subst (fun i => emb (ts i)) =
      mapAppendClause F (a.subst ts) (b.subst ts) (x.subst ts) (d.subst ts)
        (r.subst ts) (u.subst ts) (l.subst ts) (o.subst ts) := by
  simp only [mapAppendClause,appended,mapped,impSubst,conjunctionSubst,
    graph2,graph3,programSubst,consTermSubst,emptySubst]

private theorem clauseRename {β : Type} (F : Program 3) (a b x d r u l o : OTerm α) (j : α → β) :
    (mapAppendClause F a b x d r u l o).relabel j =
      mapAppendClause F (a.relabel j) (b.relabel j) (x.relabel j) (d.relabel j)
        (r.relabel j) (u.relabel j) (l.relabel j) (o.relabel j) := by
  simp only [mapAppendClause,appended,mapped,impRename,conjunctionRename,graph2Rename,graph3Rename]

private theorem atRename {β : Type} (F : Program 3) (a b x d r : OTerm α) (j : α → β) :
    (mapAppendAt F a b x d r).relabel j =
      mapAppendAt F (a.relabel j) (b.relabel j) (x.relabel j) (d.relabel j) (r.relabel j) := by
  unfold mapAppendAt
  rw [allBlockRename]
  have comp : ((Sum.map j id : α ⊕ Fin 3 → β ⊕ Fin 3) ∘ Sum.inl) = Sum.inl ∘ j := rfl
  simp only [mapAppendMatrix,clauseRename,Term.relabel_relabel,comp,Term.relabel] <;> rfl

private theorem atSubst {β : Type} (F : Program 3) (a b x d r : OTerm α) (ts : α → OTerm β) :
    (mapAppendAt F a b x d r).subst (fun i => emb (ts i)) =
      mapAppendAt F (a.subst ts) (b.subst ts) (x.subst ts) (d.subst ts) (r.subst ts) := by
  unfold mapAppendAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [mapAppendMatrix,clauseSubst,liftSubst,Term.subst,Sum.elim_inr] <;> rfl

private theorem atMotiveCode (F : Program 3) (a b x d r : OTerm α) :
    atCode (mapAppendMotive F b x d r) a = mapAppendAt F a b x d r := by
  rw [atCode,instantiate,bindEmbedding]
  unfold mapAppendMotive
  rw [atSubst]
  simp only [liftBind,varBind]

private theorem atMotiveIndex (F : Program 3) (b x d r : OTerm α) (i : Fin 3) :
    atIndex (mapAppendMotive F b x d r) i = mapAppendAt F (.var (.inr i))
      (b.relabel Sum.inl) (x.relabel Sum.inl) (d.relabel Sum.inl) (r.relabel Sum.inl) := by
  unfold atIndex mapAppendMotive
  rw [atRename]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem useAt (F : Program 3) (a b x d r u l o : OTerm α)
    (rule : D B Γ (mapAppendAt F a b x d r)) (app : D B Γ (appended a b u))
    (left : D B Γ (mapped F a x d l)) (combined : D B Γ (mapped F u x d o)) :
    D B Γ (appended l r o) := by
  obtain ⟨proof⟩ := actualFiniteUniversalElimination B α 3 Γ (mapAppendMatrix F a b x d r)
    (fun i => emb (![u,l,o] i)) rule
  have witness : (mapAppendMatrix F a b x d r).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![u,l,o] i))) =
      mapAppendClause F a b x d r u l o := by
    let values : Fin 3 → OTerm α := ![u,l,o]
    have bridge : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (values i))) =
        (fun n => emb (Sum.elim FirstOrder.Language.Term.var values n)) := by
      funext i
      cases i <;> rfl
    change (mapAppendMatrix F a b x d r).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (values i))) = _
    rw [bridge]
    simp only [mapAppendMatrix,clauseSubst,witnessLift,Term.subst,Sum.elim_inr,values] <;> rfl
  rw [witness] at proof
  obtain ⟨a'⟩ := app
  obtain ⟨l'⟩ := left
  obtain ⟨o'⟩ := combined
  exact ⟨Derivation.implicationElimination proof
    (Derivation.conjunctionIntroduction a' (Derivation.conjunctionIntroduction l' o'))⟩

private theorem introAt (F : Program 3) (a b x d r : OTerm α)
    (prove : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u l o : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (appended (a.relabel j) (b.relabel j) u) →
      D B Δ (mapped F (a.relabel j) (x.relabel j) (d.relabel j) l) →
      D B Δ (mapped F u (x.relabel j) (d.relabel j) o) →
      D B Δ (appended l (r.relabel j) o)) : D B Γ (mapAppendAt F a b x d r) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (mapAppendMatrix F a b x d r)
  let j : α → α ⊕ Fin 3 := Sum.inl
  let u : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let l : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let o : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let A := appended (a.relabel j) (b.relabel j) u ⊓
    (mapped F (a.relabel j) (x.relabel j) (d.relabel j) l ⊓ mapped F u (x.relabel j) (d.relabel j) o)
  let Δ := A :: Γ.map (fun f => f.relabel j)
  have reports : Derivation B Δ A := Derivation.hypothesis List.mem_cons_self
  obtain ⟨done⟩ := prove (α ⊕ Fin 3) j Δ u l o
    (fun q member => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,member,rfl⟩))
    ⟨Derivation.conjunctionLeft reports⟩ ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reports)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reports)⟩
  exact ⟨Derivation.implicationIntroduction done⟩

private theorem nilReport (F : Program 3) (b x d r u l o : OTerm α)
    (fixed : D B Γ (mapped F b x d r)) (app : D B Γ (appended z b u))
    (left : D B Γ (mapped F z x d l)) (combined : D B Γ (mapped F u x d o)) :
    D B Γ (appended l r o) := by
  have atRight := headTransport (scratchMap F) o u b ![x,d] (appendZeroRecover u b app) combined
  obtain ⟨actual⟩ := valueUnique (scratchMap F) o r ![b,x,d] atRight fixed
  obtain ⟨empty⟩ := exact_ScratchMapNilRead F B α Γ x d l left
  have zeroAt := appendZeroValue (body:=B) (Gamma:=Γ) r
  have leftAt := headTransport append r z l ![r] ⟨symm empty⟩ zeroAt
  exact outputTransport append r o ![l,r] ⟨symm actual⟩ leftAt

private structure ConsInputs (F : Program 3) (B : Positive (Fin 1)) (Γ : List (Formula α))
    (a h t b x d r u l o : OTerm α) : Prop where
  cell : D B Γ (consGraph a h t)
  earlier : D B Γ (mapAppendAt F t b x d r)
  append : D B Γ (appended a b u)
  left : D B Γ (mapped F a x d l)
  combined : D B Γ (mapped F u x d o)

private theorem ConsInputs.move {β : Type} {Δ : List (Formula β)} {F : Program 3}
    {a h t b x d r u l o : OTerm α} (parts : ConsInputs F B Γ a h t b x d r u l o)
    (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    ConsInputs F B Δ (a.relabel j) (h.relabel j) (t.relabel j) (b.relabel j)
      (x.relabel j) (d.relabel j) (r.relabel j) (u.relabel j) (l.relabel j) (o.relabel j) := by
  exact ⟨by simpa only [consGraphRename] using renameInto parts.cell j Δ keep,
    by simpa only [atRename] using renameInto parts.earlier j Δ keep,
    by simpa only [appended,graph2Rename] using renameInto parts.append j Δ keep,
    by simpa only [mapped,graph3Rename] using renameInto parts.left j Δ keep,
    by simpa only [mapped,graph3Rename] using renameInto parts.combined j Δ keep⟩

private theorem consReport (F : Program 3) (a h t b x d r u l o : OTerm α)
    (parts : ConsInputs F B Γ a h t b x d r u l o) : D B Γ (appended l r o) := by
  apply programCases append ![t,b] _
  intro β j Δ rest keep tailAppend
  simp only [binaryInputsRename] at tailAppend
  simp only [appended,graph2Rename]
  let a₁ := a.relabel j
  let h₁ := h.relabel j
  let t₁ := t.relabel j
  let b₁ := b.relabel j
  let x₁ := x.relabel j
  let d₁ := d.relabel j
  let r₁ := r.relabel j
  let u₁ := u.relabel j
  let l₁ := l.relabel j
  let o₁ := o.relabel j
  let p := parts.move j keep
  have tail := consForward a₁ h₁ t₁ b₁ rest u₁ p.cell tailAppend p.append
  apply exact_ScratchMapConsCases F B β Δ a₁ x₁ d₁ h₁ t₁ l₁ _ p.cell p.left
  intro γ k Θ imageHead imageTail keep₂ headMap tailMap leftCell
  simp only [graph2Rename]
  have tailCell := renameInto tail k Θ keep₂
  rw [consGraphRename] at tailCell
  have p₂ := p.move k keep₂
  let h₂ := h₁.relabel k
  let t₂ := t₁.relabel k
  let b₂ := b₁.relabel k
  let x₂ := x₁.relabel k
  let d₂ := d₁.relabel k
  let r₂ := r₁.relabel k
  let u₂ := u₁.relabel k
  let l₂ := l₁.relabel k
  let o₂ := o₁.relabel k
  let joinedTail := rest.relabel k
  have smaller := renameInto (show D B Δ (appended t₁ b₁ rest) from tailAppend) k Θ keep₂
  rw [graph2Rename] at smaller
  apply exact_ScratchMapConsCases F B γ Θ u₂ x₂ d₂ h₂ joinedTail o₂ _ tailCell p₂.combined
  intro δ m Ω head' combinedTail keep₃ headRun tailRun joinedCell
  simp only [graph2Rename]
  have headAt := renameInto (show D B Θ (graph3 F imageHead x₂ d₂ h₂) from headMap) m Ω keep₃
  rw [graph3Rename] at headAt
  have p₃ := p₂.move m keep₃
  have tailAt := renameInto (show D B Θ (mapped F t₂ x₂ d₂ imageTail) from tailMap) m Ω keep₃
  rw [graph3Rename] at tailAt
  have atApp := renameInto smaller m Ω keep₃
  rw [graph2Rename] at atApp
  have leftAt := renameInto leftCell m Ω keep₃
  rw [consGraphRename] at leftAt
  have tailSame := useAt F (t₂.relabel m) (b₂.relabel m) (x₂.relabel m) (d₂.relabel m)
    (r₂.relabel m) (joinedTail.relabel m) (imageTail.relabel m) combinedTail
    p₃.earlier atApp tailAt tailRun
  have headSame := valueUnique F (imageHead.relabel m) head'
    ![x₂.relabel m,d₂.relabel m,h₂.relabel m] headAt headRun
  have left := headTransport consCode (l₂.relabel m) (imageHead.relabel m) head'
    ![imageTail.relabel m] headSame leftAt
  exact consBackward (l₂.relabel m) head' (imageTail.relabel m) (r₂.relabel m) combinedTail
    (o₂.relabel m) left tailSame joinedCell

private theorem allCons (F : Program 3) (b x d r : OTerm α) :
    D B Γ (constructors (mapAppendMotive F b x d r)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (mapAppendMotive F b x d r))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let a : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let Cell := consGraph a h t
  let Earlier := mapAppendAt F t (b.relabel j) (x.relabel j) (d.relabel j) (r.relabel j)
  let Δ := Earlier :: Cell :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (Cell.imp ((atIndex (mapAppendMotive F b x d r) 2).imp (atIndex (mapAppendMotive F b x d r) 0)))
  simp only [atMotiveIndex]
  have cell : D B Δ Cell := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have old : D B Δ Earlier := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have report : D B Δ (mapAppendAt F a (b.relabel j) (x.relabel j) (d.relabel j) (r.relabel j)) := by
    apply introAt F a (b.relabel j) (x.relabel j) (d.relabel j) (r.relabel j)
    intro β k Θ u l o keep app left combined
    have physical := renameInto cell k Θ keep
    rw [consGraphRename] at physical
    have earlier := renameInto old k Θ keep
    rw [atRename] at earlier
    exact consReport F (a.relabel k) (h.relabel k) (t.relabel k) ((b.relabel j).relabel k)
      ((x.relabel j).relabel k) ((d.relabel j).relabel k) ((r.relabel j).relabel k) u l o
      ⟨physical,earlier,app,left,combined⟩
  obtain ⟨result⟩ := report
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction result)⟩

theorem exact_OpenScratchMapAppend : OpenScratchMapAppend := by
  intro F B α Γ a b x d r u l o fixed app left combined
  have base : D B Γ (atCode (mapAppendMotive F b x d r) z) := by
    rw [atMotiveCode]
    apply introAt F z b x d r
    intro β j Δ u' l' o' keep ap lp cp
    rw [zRelabel] at ap lp
    have result := renameInto fixed j Δ keep
    rw [graph3Rename] at result
    exact nilReport F (b.relabel j) (x.relabel j) (d.relabel j) (r.relabel j) u' l' o' result ap lp cp
  obtain ⟨nil⟩ := base
  obtain ⟨cons⟩ := allCons (B:=B) (Γ:=Γ) F b x d r
  have p : D B Γ (premises (mapAppendMotive F b x d r)) := ⟨Derivation.conjunctionIntroduction nil cons⟩
  have all := actualOriginalListInductionAtCode B α Γ (mapAppendMotive F b x d r) a p
  rw [atMotiveCode] at all
  exact useAt F a b x d r u l o all app left combined

#print axioms exact_OpenScratchMapAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1
