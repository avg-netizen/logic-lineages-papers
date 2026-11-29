module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Open the original recursive syntax and admission guards in both directions.
Frozen target SHA-256 `a543891a51a222770c54bd3d871548ad36ef921aa60d5ce52f70cf84a0f01629`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue successorValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (field cursor)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports packedBody packedBodyRename rawConsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (typeAtChild listAtChild)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1 (rawConstructorArity)
open Paper16AccessibilityMilestoneStructuralStackConstructorRouteProofV1 (exact_RawConstructorRoute)
open Paper16AccessibilityMilestoneStructuralStackRawRankBuildProofV1 (exact_OpenRawRankBuild)
open Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1 (exact_OpenRawRankRead)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankColumnLookup)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev P (B : Positive (Fin 1)) (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

private def get (i : Nat) : Program 4 := unaryAfter (field i) currentKey

private def arms (Ann Ty Head Arrow : Program 1) : Fin 7 → Program 4 :=
  let ty (i : Nat) := unaryAfter Ty (get i)
  let hd := unaryAfter Head (get 0)
  let term (i : Nat) := typeAtChild (get i)
  let args (i : Nat) := listAtChild (get i)
  let ar := unaryAfter Arrow (binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1)))
  ![ty 0,ty 0,conjunction (ty 0) (conjunction ar (term 1)),ty 0,
    conjunction hd (args 1),
    conjunction hd (conjunction (ty 1) (conjunction (args 3) (args 4))),
    conjunction (ty 0) (conjunction (ty 1) (conjunction (term 2) (term 3)))]

private theorem validRename {β : Type} (f : Program 1) (x : OTerm α) (r : α → β) :
    (valid f x).relabel r = valid f (x.relabel r) := by
  simp only [valid,programRename,oneRename,sucRelabel,zRelabel]

private theorem andRename {β : Type} (p q : Formula α) (r : α → β) :
    (p ⊓ q).relabel r = p.relabel r ⊓ q.relabel r := rfl

private theorem atCurrentKey (p old : OTerm α) :
    G B Γ currentKey (suc p) ![p,old,z,z] :=
  unaryGraph .succ (.projection 0) (suc p) p ![p,old,z,z] (successorValue ![p])
    (projectionValue 0 ![p,old,z,z])

private theorem selectReport (raw : OTerm α) (fields : List (OTerm α))
    (offset i : Nat) (value : OTerm α)
    (held : Reports B Γ raw (cursor offset) fields)
    (selected : fields[i]? = some value) :
    G B Γ (field (offset+i)) value ![raw] := by
  induction i generalizing offset fields with
  | zero =>
    cases fields with
    | nil => simp at selected
    | cons x rest =>
      have hx : x = value := Option.some.inj selected
      subst x
      exact held.1
  | succ i ih =>
    cases fields with
    | nil => simp at selected
    | cons x rest =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih rest (offset+1) held.2 selected

private theorem readField (tag j : Nat) (fields : List (OTerm α)) (old value : OTerm α)
    (selected : fields[j]? = some value) :
    let p := pairTerm (numeral tag) (packedBody fields)
    G B Γ (get j) value ![p,old,z,z] := by
  intro p
  let raw := rawCons (numeral tag) (packedBody fields)
  have data := (packedNode (body := B) (Γ := Γ) (literal 1 tag) (numeral tag) fields
    (literalGraph tag ![raw])).2
  have fieldReport : G B Γ (field j) value ![raw] := by
    simpa only [Nat.zero_add] using selectReport raw fields 0 j value data selected
  exact unaryGraph (field j) currentKey value raw ![p,old,z,z] fieldReport (atCurrentKey p old)

private theorem gateRead (gate : Program 1) (read : Program 4) (v : OTerm α) (tape : Fin 4 → OTerm α)
    (selected : G B Γ read v tape) :
    (G B Γ (unaryAfter gate read) (suc z) tape ↔ P B Γ (valid gate v)) := by
  constructor
  · intro report
    apply compositionRecover gate (fun _ : Fin 1 => read) (suc z) tape ![v] report
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  · intro report
    exact unaryGraph gate read (suc z) v tape report selected

private theorem bothReports (left right : Program 4) (tape : Fin 4 → OTerm α) :
    (G B Γ (conjunction left right) (suc z) tape ↔
      G B Γ left (suc z) tape ∧ G B Γ right (suc z) tape) := by
  constructor
  · intro report
    obtain ⟨d⟩ := conjunctionRecover left right tape report
    exact ⟨⟨.conjunctionLeft d⟩,⟨.conjunctionRight d⟩⟩
  · rintro ⟨l,r⟩
    exact conjunctionAccept left right tape l r

private theorem two {p q : Formula α} :
    (P B Γ (p ⊓ q)) ↔ (P B Γ p ∧ P B Γ q) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨.conjunctionLeft h⟩,⟨.conjunctionRight h⟩⟩
  · rintro ⟨⟨a⟩,⟨b⟩⟩
    exact ⟨.conjunctionIntroduction a b⟩

private theorem atPacked (Ann Ty Head Arrow : Program 1) (tag : Fin 7)
    (fields : List (OTerm α)) (goal : Formula α)
    (arity : fields.length = rawConstructorArity tag)
    (validate : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ (scratchTable guardBase (guardStage Ann Ty Head Arrow)) old
        ![pairTerm (numeral tag.val) (packedBody (fields.map (fun x => x.relabel j))),z,z] →
      (G B Δ (arms Ann Ty Head Arrow tag) (suc z)
        ![pairTerm (numeral tag.val) (packedBody (fields.map (fun x => x.relabel j))),old,z,z] ↔
        P B Δ (goal.relabel j))) :
    (P B Γ (valid (termGuard Ann Ty Head Arrow) (rawCons (numeral tag.val) (packedBody fields))) ↔
      P B Γ goal) := by
  let p := pairTerm (numeral tag.val) (packedBody fields)
  let term := termGuardStage Ann Ty Head Arrow
  have route {β : Type} (fs : List (OTerm β)) (Δ : List (Formula β)) (old : OTerm β)
      (arity' : fs.length = rawConstructorArity tag) :
      let k := pairTerm (numeral tag.val) (packedBody fs)
      (G B Δ term (suc z) ![k,old,z,z] ↔ G B Δ (arms Ann Ty Head Arrow tag) (suc z) ![k,old,z,z]) := by
    intro k
    exact exact_RawConstructorRoute (constantZero 4) (arms Ann Ty Head Arrow) tag B β Δ k old
      (suc z) fs arity' (atCurrentKey k old)
  constructor
  · intro held
    apply exact_OpenRawRankRead guardBase term argsGuardStage true B α Γ p (suc z) goal held
    intro β j Δ old keep table stage
    simp only [p,typedPairRename,numeralRename,packedBodyRename,sucRelabel,zRelabel] at table stage
    let fs := fields.map (fun x => x.relabel j)
    have arity' : fs.length = rawConstructorArity tag := by simp only [fs,List.length_map,arity]
    exact (validate β j Δ old keep table).mp ((route fs Δ old arity').mp stage)
  · intro desired
    apply exact_OpenRawRankBuild guardBase term argsGuardStage true B α Γ p (suc z)
    intro β j Δ old keep table
    simp only [p,typedPairRename,numeralRename,packedBodyRename,sucRelabel,zRelabel] at table ⊢
    let fs := fields.map (fun x => x.relabel j)
    have arity' : fs.length = rawConstructorArity tag := by simp only [fs,List.length_map,arity]
    exact (route fs Δ old arity').mpr ((validate β j Δ old keep table).mpr (renameInto desired j Δ keep))

private theorem fieldGate (gate : Program 1) (tag i : Nat) (fields : List (OTerm α))
    (old value : OTerm α) (selected : fields[i]? = some value) :
    let p := pairTerm (numeral tag) (packedBody fields)
    (G B Γ (unaryAfter gate (get i)) (suc z) ![p,old,z,z] ↔ P B Γ (valid gate value)) :=
  gateRead gate (get i) value _ (readField tag i fields old value selected)

private theorem termChild (Ann Ty Head Arrow : Program 1) (tag i : Nat)
    (fields : List (OTerm α)) (old child : OTerm α)
    (selected : fields[i]? = some child) (inside : child ∈ fields) :
    let p := pairTerm (numeral tag) (packedBody fields)
    G B Γ (scratchTable guardBase (guardStage Ann Ty Head Arrow)) old ![p,z,z] →
    (G B Γ (typeAtChild (get i)) (suc z) ![p,old,z,z] ↔
      P B Γ (valid (termGuard Ann Ty Head Arrow) child)) := by
  intro p table
  exact exact_RawRankColumnLookup guardBase (guardStage Ann Ty Head Arrow) (get i) cellHead
    B α Γ p old child (suc z) table (exact_PackedRawFieldBound B α Γ (numeral tag) fields child inside)
    (readField tag i fields old child selected)

private theorem argsChild (Ann Ty Head Arrow : Program 1) (tag i : Nat)
    (fields : List (OTerm α)) (old child : OTerm α)
    (selected : fields[i]? = some child) (inside : child ∈ fields) :
    let p := pairTerm (numeral tag) (packedBody fields)
    G B Γ (scratchTable guardBase (guardStage Ann Ty Head Arrow)) old ![p,z,z] →
    (G B Γ (listAtChild (get i)) (suc z) ![p,old,z,z] ↔
      P B Γ (valid (argsGuard Ann Ty Head Arrow) child)) := by
  intro p table
  exact exact_RawRankColumnLookup guardBase (guardStage Ann Ty Head Arrow) (get i) cellTail
    B α Γ p old child (suc z) table (exact_PackedRawFieldBound B α Γ (numeral tag) fields child inside)
    (readField tag i fields old child selected)

private theorem arrowAtStage (Ann Arrow : Program 1) (dm child cd old : OTerm α)
    (ann : G B Γ Ann cd ![child]) :
    let p := pairTerm (numeral 2) (packedBody [dm,child])
    let compute := binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1))
    (G B Γ (unaryAfter Arrow compute) (suc z) ![p,old,z,z] ↔
      P B Γ (valid Arrow (rawCons dm cd))) := by
  intro p compute
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  have domain := readField (B := B) (Γ := Γ) 2 0 [dm,child] old dm rfl
  have contents := readField (B := B) (Γ := Γ) 2 1 [dm,child] old child rfl
  have bodyType := unaryGraph Ann (get 1) cd child xs ann contents
  apply gateRead Arrow compute (rawCons dm cd) xs
  exact binaryGraph fieldCons (get 0) (unaryAfter Ann (get 1)) (rawCons dm cd)
    dm cd xs (consGraph dm cd) domain bodyType

theorem exact_GuardAtoms : GuardAtoms := by
  intro Ann Ty Head Arrow B α Γ ty index T
  refine ⟨?_,?_,?_⟩
  · apply atPacked Ann Ty Head Arrow 0 [ty,index] (valid Ty ty) rfl
    intro β j Δ old keep table
    simp only [validRename]
    exact fieldGate Ty 0 0 [ty.relabel j,index.relabel j] old (ty.relabel j) rfl
  · apply atPacked Ann Ty Head Arrow 1 [ty,index] (valid Ty ty) rfl
    intro β j Δ old keep table
    simp only [validRename]
    exact fieldGate Ty 1 0 [ty.relabel j,index.relabel j] old (ty.relabel j) rfl
  · apply atPacked Ann Ty Head Arrow 3 [ty] (valid Ty ty) rfl
    intro β j Δ old keep table
    simp only [validRename]
    exact fieldGate Ty 3 0 [ty.relabel j] old (ty.relabel j) rfl

theorem exact_GuardLambda : GuardLambda := by
  intro Ann Ty Head Arrow B α Γ dom child cod T ann
  apply atPacked Ann Ty Head Arrow 2 [dom,child]
    (valid Ty dom ⊓ (valid Arrow (rawCons dom cod) ⊓ valid T child)) rfl
  intro β j Δ old keep table
  simp only [validRename,andRename,rawConsRename]
  let d := dom.relabel j
  let q := child.relabel j
  let c := cod.relabel j
  let fs := [d,q]
  let p := pairTerm (numeral 2) (packedBody fs)
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let t0 := unaryAfter Ty (get 0)
  let ar := unaryAfter Arrow (binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1)))
  let bodyTerm := typeAtChild (get 1)
  have own := renameInto ann j Δ keep
  simp only [programRename,oneRename] at own
  have a := fieldGate (B := B) (Γ := Δ) Ty 2 0 fs old d rfl
  have b := arrowAtStage Ann Arrow d q c old own
  have k := termChild Ann Ty Head Arrow 2 1 fs old q rfl (by simp [fs]) table
  have under := (bothReports ar bodyTerm xs).trans ((and_congr b k).trans two.symm)
  exact (bothReports t0 (conjunction ar bodyTerm) xs).trans ((and_congr a under).trans two.symm)

theorem exact_GuardOrdinary : GuardOrdinary := by
  intro Ann Ty Head Arrow B α Γ head base T A
  apply atPacked Ann Ty Head Arrow 4 [head,base] (valid Head head ⊓ valid A base) rfl
  intro β j Δ old keep table
  simp only [validRename,andRename]
  let h := head.relabel j
  let a := base.relabel j
  let fs := [h,a]
  let p := pairTerm (numeral 4) (packedBody fs)
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  have byHead := fieldGate (B := B) (Γ := Δ) Head 4 0 fs old h rfl
  have byArgs := argsChild Ann Ty Head Arrow 4 1 fs old a rfl (by simp [fs]) table
  exact (bothReports (unaryAfter Head (get 0)) (listAtChild (get 1)) xs).trans
    ((and_congr byHead byArgs).trans two.symm)

theorem exact_GuardNumbered : GuardNumbered := by
  intro Ann Ty Head Arrow B α Γ head ty mark base extra T A
  apply atPacked Ann Ty Head Arrow 5 [head,ty,mark,base,extra]
    (valid Head head ⊓ (valid Ty ty ⊓ (valid A base ⊓ valid A extra))) rfl
  intro β j Δ old keep table
  simp only [validRename,andRename]
  let h := head.relabel j
  let t := ty.relabel j
  let b := base.relabel j
  let e := extra.relabel j
  let fs := [h,t,mark.relabel j,b,e]
  let p := pairTerm (numeral 5) (packedBody fs)
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let h0 := unaryAfter Head (get 0)
  let t1 := unaryAfter Ty (get 1)
  let a3 := listAtChild (get 3)
  let a4 := listAtChild (get 4)
  have byHead := fieldGate (B := B) (Γ := Δ) Head 5 0 fs old h rfl
  have byType := fieldGate (B := B) (Γ := Δ) Ty 5 1 fs old t rfl
  have byBase := argsChild Ann Ty Head Arrow 5 3 fs old b rfl (by simp [fs]) table
  have byExtra := argsChild Ann Ty Head Arrow 5 4 fs old e rfl (by simp [fs]) table
  have lists := (bothReports a3 a4 xs).trans ((and_congr byBase byExtra).trans two.symm)
  have typed := (bothReports t1 (conjunction a3 a4) xs).trans ((and_congr byType lists).trans two.symm)
  exact (bothReports h0 (conjunction t1 (conjunction a3 a4)) xs).trans
    ((and_congr byHead typed).trans two.symm)

theorem exact_GuardApplication : GuardApplication := by
  intro Ann Ty Head Arrow B α Γ dom cod fn arg T
  apply atPacked Ann Ty Head Arrow 6 [dom,cod,fn,arg]
    (valid Ty dom ⊓ (valid Ty cod ⊓ (valid T fn ⊓ valid T arg))) rfl
  intro β j Δ old keep table
  simp only [validRename,andRename]
  let d := dom.relabel j
  let c := cod.relabel j
  let f := fn.relabel j
  let a := arg.relabel j
  let fs := [d,c,f,a]
  let p := pairTerm (numeral 6) (packedBody fs)
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let t0 := unaryAfter Ty (get 0)
  let t1 := unaryAfter Ty (get 1)
  let f2 := typeAtChild (get 2)
  let a3 := typeAtChild (get 3)
  have byDom := fieldGate (B := B) (Γ := Δ) Ty 6 0 fs old d rfl
  have byCod := fieldGate (B := B) (Γ := Δ) Ty 6 1 fs old c rfl
  have byFn := termChild Ann Ty Head Arrow 6 2 fs old f rfl (by simp [fs]) table
  have byArg := termChild Ann Ty Head Arrow 6 3 fs old a rfl (by simp [fs]) table
  have operands := (bothReports f2 a3 xs).trans ((and_congr byFn byArg).trans two.symm)
  have typed := (bothReports t1 (conjunction f2 a3) xs).trans ((and_congr byCod operands).trans two.symm)
  exact (bothReports t0 (conjunction t1 (conjunction f2 a3)) xs).trans
    ((and_congr byDom typed).trans two.symm)

private theorem listsAtStage (Ann Ty Head Arrow : Program 1) (head tail old : OTerm α) :
    let p := pairTerm head tail
    G B Γ (scratchTable guardBase (guardStage Ann Ty Head Arrow)) old ![p,z,z] →
    (G B Γ argsGuardStage (suc z) ![p,old,z,z] ↔
      P B Γ (valid (termGuard Ann Ty Head Arrow) head ⊓ valid (argsGuard Ann Ty Head Arrow) tail)) := by
  intro p table
  let R := guardStage Ann Ty Head Arrow
  let raw := rawCons head tail
  let xs : Fin 4 → OTerm α := ![p,old,z,z]
  let control := unaryAfter cellGood currentKey
  let h := unaryAfter cellHead currentKey
  let t := unaryAfter cellTail currentKey
  let left := typeAtChild h
  let right := listAtChild t
  let run := conjunction left right
  have current : G B Γ currentKey raw xs := atCurrentKey p old
  obtain ⟨c⟩ := canonicalCell (body := B) (Γ := Γ) head tail
  have positive : G B Γ control (suc z) xs :=
    unaryGraph cellGood currentKey (suc z) raw xs ⟨.conjunctionLeft c⟩ current
  have ha : G B Γ h head xs :=
    unaryGraph cellHead currentKey head raw xs ⟨.conjunctionLeft (.conjunctionRight c)⟩ current
  have tl : G B Γ t tail xs :=
    unaryGraph cellTail currentKey tail raw xs ⟨.conjunctionRight (.conjunctionRight c)⟩ current
  obtain ⟨earlier,shorter⟩ := exact_OpenRawConsBounds B α Γ head tail
  have first := exact_RawRankColumnLookup guardBase R h cellHead B α Γ p old head (suc z) table earlier ha
  have rest := exact_RawRankColumnLookup guardBase R t cellTail B α Γ p old tail (suc z) table shorter tl
  have exactBranch : G B Γ argsGuardStage (suc z) xs ↔ G B Γ run (suc z) xs :=
    ⟨successorBranchElim control (constantZero 4) run (suc z) z xs positive,
      successorBranchIntro control (constantZero 4) run (suc z) z xs positive⟩
  exact exactBranch.trans ((bothReports left right xs).trans ((and_congr first rest).trans two.symm))

theorem exact_GuardArgCons : GuardArgCons := by
  intro Ann Ty Head Arrow B α Γ head tail T A
  let p := pairTerm head tail
  let goal := valid T head ⊓ valid A tail
  let term := termGuardStage Ann Ty Head Arrow
  constructor
  · intro held
    apply exact_OpenRawRankRead guardBase term argsGuardStage false B α Γ p (suc z) goal held
    intro β j Δ old keep table stage
    simp only [p,typedPairRename,sucRelabel,zRelabel] at table stage
    simp only [goal,validRename,andRename]
    exact (listsAtStage Ann Ty Head Arrow (head.relabel j) (tail.relabel j) old table).mp stage
  · intro wanted
    apply exact_OpenRawRankBuild guardBase term argsGuardStage false B α Γ p (suc z)
    intro β j Δ old keep table
    simp only [p,typedPairRename,sucRelabel,zRelabel] at table ⊢
    have ready := renameInto wanted j Δ keep
    simp only [validRename,andRename] at ready
    exact (listsAtStage Ann Ty Head Arrow (head.relabel j) (tail.relabel j) old table).mpr ready

#print axioms exact_GuardAtoms
#print axioms exact_GuardLambda
#print axioms exact_GuardOrdinary
#print axioms exact_GuardNumbered
#print axioms exact_GuardApplication
#print axioms exact_GuardArgCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
