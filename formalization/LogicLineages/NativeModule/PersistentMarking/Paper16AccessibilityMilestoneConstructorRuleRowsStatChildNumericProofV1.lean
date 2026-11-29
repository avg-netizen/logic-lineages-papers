module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreCalibrationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeSelectorEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowArithmeticDirectAlgorithmChecks (exact_LiteralOccurrenceDecoders)
open NumberedWindowArithmeticDirectAlgorithmTargets (entry witness)
open NumberedWindowArithmeticDirectCode (encodeDirectWitness)
open NumberedWindowArithmeticDirectCodeChecks (exact_DirectMultisetWitnessCodec)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness InsertedOccurrence)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec exact_ExactOrderedFieldCodec)
open NumberedWindowArithmeticFields (encodeNode)
open NumberedWindowArithmeticLeastClass (leastCode)
open NumberedWindowArithmeticNodeProof (nodeRound)
open NumberedWindowArithmeticPathCode (encodeClassEdge encodeClassHop encodeClassPath)
open NumberedWindowArithmeticRawRootCode (encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticWitnessListCode (encodeListOf)
open NumberedWindowClassPathWitnessBits (ClassEdgeWitness ClassHop)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDirectAlgorithm (direct directLists readWitness)
open NumberedWindowFieldAlgorithm (pack unpack unpackNode)
open NumberedWindowInternalDirectCoreCalibrationProof (exact_OriginalDirectCoreNumeric)
open NumberedWindowInternalDirectCoreNumericTargets (PositiveFit)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparsePathAdvanceEvaluationProof (actualStep)
open NumberedWindowInternalSparsePathEnvelope (run hopSource hopWitness hopRawTarget edgeWitness field)
open NumberedWindowInternalSparsePathEnvelopeSelectorEvaluationProof (edgeProjections hopProjections)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowPrimitiveWitnessBits (markBit ReplacementWitness)
open NumberedWindowRawWitnessBits (RawWitness)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1 (exact_LabelRootPayloads)
open Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericProofV1 (exact_NumericPathReplay)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1 (statDirectWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1 (statInsertion)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1 (markEdges lowerEdges lambdaEdge addressEdges)

private def LabelWitness (w : RawWitness) : Prop :=
  (∃ n, w = .root (.mark n)) ∨ w = .root .lower ∨ ∃ child, w = .lam child

private theorem lowerWitnesses (f : Head) (ty : Ty) (bs es : NArgs) (n l : Nat)
    (edge : ClassEdgeWitness) (present : edge ∈ lowerEdges f ty bs es n l) :
    edge.witness = .root .lower := by
  induction n with
  | zero => simp [lowerEdges] at present
  | succ n ih =>
    by_cases keep : l ≤ n
    · simp only [lowerEdges,if_pos keep,List.mem_cons] at present
      rcases present with rfl | tail
      · rfl
      · exact ih tail
    · simp [lowerEdges,keep] at present

private theorem labelWitnesses (a b : NTerm) (edge : ClassEdgeWitness) (present : edge ∈ markEdges a b) :
    LabelWitness edge.witness := by
  cases a <;> cases b <;> simp only [markEdges,List.not_mem_nil] at present
  · obtain ⟨prior,_,rfl⟩ := List.mem_map.mp present
    exact Or.inr (Or.inr ⟨prior.witness,rfl⟩)
  · have same := List.mem_singleton.mp present
    subst edge
    exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl (lowerWitnesses _ _ _ _ _ _ edge present))

private theorem addressOrigin {S K Γ τ} (rows : List ClassEdgeWitness) (hops : List ClassHop)
    (got : addressEdges S K Γ τ rows = some hops) :
    ∀ h ∈ hops, h.edge ∈ rows := by
  induction rows generalizing hops with
  | nil =>
    have same : ([] : List ClassHop) = hops := Option.some.inj got
    subst hops
    exact fun _ bad => nomatch bad
  | cons edge tail ih =>
    cases least : leastCode S K Γ τ edge.target with
    | none => simp [addressEdges,least] at got
    | some c =>
      cases rest : addressEdges S K Γ τ tail with
      | none => simp [addressEdges,least,rest] at got
      | some before =>
        have code : (⟨c,edge⟩ : ClassHop) :: before = hops :=
          Option.some.inj (by simpa [addressEdges,least,rest] using got)
        subst hops
        intro h member
        rcases List.mem_cons.mp member with rfl | past
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih before rest h past)

private theorem nodeView (tag : Nat) (fs : List Nat) :
    unpackNode (encodeNode tag fs) = some (tag,fs) := by
  rw [← exact_ExactTaggedNodeCodec.2]
  exact nodeRound tag fs

private theorem labelNontrigger (w : RawWitness) (label : LabelWitness w) (ctx ty a b : Nat) :
    evaluate (rawRootAt 4 1) (ctx ::ᵥ ty ::ᵥ a ::ᵥ encodeWitness w ::ᵥ b ::ᵥ nil) = 0 := by
  by_contra fired
  obtain ⟨payload,fs,outer,inner,_⟩ := exact_LabelRootPayloads 4 1 ctx ty a (encodeWitness w) b fired
  rcases label with ⟨n,rfl⟩ | rfl | ⟨child,rfl⟩
  · simp only [encodeWitness,nodeView,Option.some.injEq,Prod.mk.injEq,List.cons.injEq] at outer
    rw [← outer.2.1,encodeRoot,nodeView] at inner
    cases inner
  · simp only [encodeWitness,nodeView,Option.some.injEq,Prod.mk.injEq,List.cons.injEq] at outer
    rw [← outer.2.1,encodeRoot,nodeView] at inner
    cases inner
  · simp [encodeWitness,nodeView] at outer

private theorem oldNewAtHop (i cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (ctx ty : Nat) (h : ClassHop) (valid : LabelWitness h.edge.witness) :
    actualStep (rawWithTarget i cv tv (nonStatRaw raw) L) ctx ty (encodeClassHop h) =
      actualStep (rawWithTarget i cv tv raw L) ctx ty (encodeClassHop h) := by
  let hop := encodeClassHop h
  have shape := hopProjections (nodeView 2 [h.targetCode,encodeClassEdge h.edge])
  have edge := edgeProjections (nodeView 1 [encodeTerm h.edge.source,encodeTerm h.edge.target,
    encodeWitness h.edge.witness])
  have encoded : run hopWitness hop = encodeWitness h.edge.witness := by
    rw [hopWitness,applyValue]
    change run edgeWitness (run (field 1) (encodeClassHop h)) = _
    rw [show run (field 1) (encodeClassHop h) = encodeClassEdge h.edge from shape.2]
    exact edge.2.1
  unfold actualStep
  rw [show run hopWitness (encodeClassHop h) = encodeWitness h.edge.witness from encoded]
  let xs := ctx ::ᵥ ty ::ᵥ run hopSource hop ::ᵥ encodeWitness h.edge.witness ::ᵥ run hopRawTarget hop ::ᵥ nil
  have eq : evaluate (nonStatRaw raw) xs = evaluate raw xs := by
    rw [nonStatRaw,evalBranch,if_pos (labelNontrigger h.edge.witness valid ctx ty _ _)]
  change evaluate (rawWithTarget i cv tv (nonStatRaw raw) L) xs =
    evaluate (rawWithTarget i cv tv raw L) xs
  simp only [rawWithTarget,conjunctionEvaluation,eq]

private theorem insertionPath {S K Γ} (removed : List NTerm) (q : NTerm) (e : InsertedOccurrence)
    (observed : statInsertion S K Γ removed q = some e) :
    ∃ hops : List ClassHop, e.certificate = encodeClassPath hops ∧
      (∀ h ∈ hops, LabelWitness h.edge.witness) := by
  cases chosen : removed.find? (fun b => markBit b q) with
  | none => simp [statInsertion,chosen] at observed
  | some b =>
    cases old : slot S K Γ b with
    | none => simp [statInsertion,chosen,old] at observed
    | some source =>
      cases new : slot S K Γ q with
      | none => simp [statInsertion,chosen,old,new] at observed
      | some target =>
        cases path : addressEdges S K Γ b.type (markEdges b q) with
        | none => simp [statInsertion,chosen,old,new,path] at observed
        | some hops =>
          have agreed : (⟨target,source,encodeClassPath hops⟩ : InsertedOccurrence) = e :=
            Option.some.inj (by simpa [statInsertion,chosen,old,new,path] using observed)
          exact ⟨hops,(congrArg InsertedOccurrence.certificate agreed).symm,
            fun h present => labelWitnesses b q h.edge (addressOrigin _ _ path h present)⟩

private theorem mapMOrigin {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (read : xs.mapM f = some ys) (y : β) (present : y ∈ ys) : ∃ x, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    have gone : ([] : List β) = ys := Option.some.inj read
    subst ys
    exact False.elim (by simpa using present)
  | cons a tail ih =>
    cases first : f a with
    | none => simp [List.mapM_cons,first] at read
    | some b =>
      cases rest : tail.mapM f with
      | none => simp [List.mapM_cons,first,rest] at read
      | some bs =>
        have same : b :: bs = ys := Option.some.inj (by simpa [List.mapM_cons,first,rest] using read)
        subst ys
        rcases List.mem_cons.mp present with rfl | after
        · exact ⟨a,first⟩
        · exact ih bs rest after

private theorem insertedReport {S K Γ} (part : ReplacementWitness)
    (w : DirectMultisetWitness) (read : statDirectWitness S K Γ part = some w) :
    part.added.mapM (statInsertion S K Γ part.removed) = some w.inserted := by
  cases kept : part.kept.mapM (slot S K Γ) with
  | none => simp [statDirectWitness,kept] at read
  | some k =>
    cases removed : part.removed.mapM (slot S K Γ) with
    | none => simp [statDirectWitness,kept,removed] at read
    | some r =>
      cases added : part.added.mapM (statInsertion S K Γ part.removed) with
      | none => simp [statDirectWitness,kept,removed,added] at read
      | some a =>
        have exact : (⟨k,r,a⟩ : DirectMultisetWitness) = w :=
          Option.some.inj (by simpa [statDirectWitness,kept,removed,added] using read)
        subst w
        rfl

theorem exact_StatChildWitnessReplay : StatChildWitnessReplay := by
  intro S K Γ i cv tv raw L part w observed e present
  obtain ⟨q,selected⟩ := mapMOrigin _ _ _ (insertedReport part w observed) e present
  obtain ⟨hops,bytes,rule⟩ := insertionPath part.removed q e selected
  rw [bytes,encodeClassPath,encodeListOf,exact_ExactOrderedFieldCodec.1,statChildPath]
  apply exact_NumericPathReplay _ _ cv tv L _ _ (hops.map encodeClassHop)
  intro ctx ty hop occurs
  obtain ⟨h,found,rfl⟩ := List.mem_map.mp occurs
  exact oldNewAtHop i cv tv raw L ctx ty h (rule h found)

private def pathBit (p : Program 3) (a c b : Nat) : Bool := decide (evaluate p (a ::ᵥ c ::ᵥ b ::ᵥ nil) = 1)

private theorem addressBit (cv tv : Program 1) (raw : Program 5) (L : Program 3) :
    PositiveFit (addressPositive cv tv raw L) (pathBit (addressPositive cv tv raw L)) := by
  intro x w y
  unfold pathBit
  rw [addressPositive,actualConjunctionEvaluation]
  split <;> rfl

private theorem sameEntries (p q : Program 3) (removed : List Nat) (es : List InsertedOccurrence)
    (all : ∀ e ∈ es, evaluate p (e.dominator ::ᵥ e.certificate ::ᵥ e.target ::ᵥ nil) =
      evaluate q (e.dominator ::ᵥ e.certificate ::ᵥ e.target ::ᵥ nil)) :
    (es.map entry).all (fun e => decide (e.2.1 ∈ removed) && pathBit p e.2.1 e.2.2 e.1) =
      (es.map entry).all (fun e => decide (e.2.1 ∈ removed) && pathBit q e.2.1 e.2.2 e.1) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons,List.all_cons,entry,pathBit,all e List.mem_cons_self]
    have tail := ih (fun a h => all a (List.mem_cons_of_mem _ h))
    simpa only [pathBit] using congrArg (fun b =>
      (decide (e.dominator ∈ removed) && decide (evaluate q
        (e.dominator ::ᵥ e.certificate ::ᵥ e.target ::ᵥ nil) = 1)) && b) tail

attribute [local irreducible] evaluate addressPositive

set_option maxHeartbeats 600000 in
theorem exact_StatChildCoreReplay : StatChildCoreReplay := by
  intro S K Γ i cv tv raw L count accepts part w source target scalar counts observed
  let P := statChildPath i cv tv raw L
  let Q := addressPositive cv tv (rawWithTarget i cv tv raw L) L
  have fp : PositiveFit P (pathBit P) := addressBit cv tv (rawWithTarget i cv tv (nonStatRaw raw) L) L
  have fq : PositiveFit Q (pathBit Q) := addressBit cv tv (rawWithTarget i cv tv raw L) L
  let tape := source ::ᵥ encodeDirectWitness w ::ᵥ target ::ᵥ nil
  change evaluate (NumberedWindowInternalDirectCoreTargets.dCore i P count) tape =
    evaluate (NumberedWindowInternalDirectCoreTargets.dCore i Q count) tape
  rw [exact_OriginalDirectCoreNumeric i P count accepts (pathBit P) scalar fp counts,
    exact_OriginalDirectCoreNumeric i Q count accepts (pathBit Q) scalar fq counts]
  have read : readWitness (encodeDirectWitness w) = some (witness w) := by
    rw [exact_LiteralOccurrenceDecoders.2,exact_DirectMultisetWitnessCodec.2.1] <;> rfl
  simp only [direct,read]
  cases unpack source with
  | none => rfl
  | some xs =>
    cases unpack target with
    | none => rfl
    | some ys =>
      have same := sameEntries P Q w.removed w.inserted
        (exact_StatChildWitnessReplay S K Γ i cv tv raw L part w observed)
      exact congrArg (fun routes : Bool =>
        (xs.all accepts && ys.all accepts &&
          decide (xs.Perm (w.kept ++ w.removed)) &&
          decide (ys.Perm (w.kept ++ (w.inserted.map entry).map Prod.fst)) &&
          !w.removed.isEmpty && routes).toNat) same

#print axioms exact_StatChildWitnessReplay
#print axioms exact_StatChildCoreReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericProofV1
