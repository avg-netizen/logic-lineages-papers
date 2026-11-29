module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1SymbolRelabelProofV1

open FirstOrder Language

theorem symbols_term_relabel {L L' : Language} (g : L →ᴸ L') {α β : Type}
    (t : L.Term α) (f : α → β) : g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with
  | var x => rfl
  | func symbol ts ih => simp only [Term.relabel, LHom.onTerm, Function.comp_def, ih]

theorem symbols_cast {L L' : Language} (g : L →ᴸ L') {α : Type} {n : Nat}
    (phi : L.BoundedFormula α n) : ∀ (m : Nat) (h : n ≤ m),
      g.onBoundedFormula (phi.castLE h) = (g.onBoundedFormula phi).castLE h := by
  induction phi with
  | falsum => intro m h; rfl
  | equal t u => intro m h; simp only [BoundedFormula.castLE, LHom.onBoundedFormula, Term.bdEqual, symbols_term_relabel]
  | rel R ts =>
    intro m h
    simp only [BoundedFormula.castLE, LHom.onBoundedFormula, Relations.boundedFormula,
      Function.comp_def, symbols_term_relabel]
  | imp p q ihp ihq => intro m h; simp only [BoundedFormula.castLE, LHom.onBoundedFormula, ihp m h, ihq m h]
  | all p ih => intro m h; simp only [BoundedFormula.castLE, LHom.onBoundedFormula, ih]

theorem symbols_relabel {L L' : Language} (g : L →ᴸ L') {α β : Type} {m n : Nat}
    (phi : L.BoundedFormula α n) (f : α → β ⊕ Fin m) :
    g.onBoundedFormula (phi.relabel f) = (g.onBoundedFormula phi).relabel f := by
  unfold BoundedFormula.relabel
  induction phi with
  | falsum => rfl
  | equal t u => simp only [BoundedFormula.mapTermRel, LHom.onBoundedFormula, Term.bdEqual, symbols_term_relabel]
  | rel R ts =>
    simp only [BoundedFormula.mapTermRel, LHom.onBoundedFormula, Relations.boundedFormula,
      id_eq, Function.comp_def, symbols_term_relabel]
  | imp p q ihp ihq => simp only [BoundedFormula.mapTermRel, LHom.onBoundedFormula, ihp, ihq]
  | all p ih => simp only [BoundedFormula.mapTermRel, LHom.onBoundedFormula, symbols_cast, ih]

theorem symbols_formula_relabel {L L' : Language} (g : L →ᴸ L') {α β : Type}
    (phi : L.Formula α) (f : α → β) :
    g.onFormula (phi.relabel f) = (g.onFormula phi).relabel f := by
  exact symbols_relabel g phi (Sum.inl ∘ f)

#print axioms symbols_relabel
#print axioms symbols_formula_relabel

end LogicLineages.PersistentMarking.Paper16ID1SymbolRelabelProofV1
