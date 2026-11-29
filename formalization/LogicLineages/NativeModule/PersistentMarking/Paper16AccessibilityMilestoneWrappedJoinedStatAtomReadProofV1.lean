module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 02e4513c8ab6178076e03d744145d1568a41c03f8958c11b5ed8d22f6cd38986. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody packedBodyRename rawConsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted atEndpoint)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairTape)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem openNode (tag arity : Nat) (q : OTerm α) (goal : Formula α)
    (hit : D B Γ (unary (header tag arity) (suc z) q))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fs : List (OTerm β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → fs.length = arity →
      D B Δ (eqn (q.relabel j) (packedEndpoint tag fs)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![z,q,z]
  have run : D B Γ (programGraph (guard tag arity) (suc z) xs) := by
    apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] (suc z) xs ![q] hit
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply exact_OpenLiteralRootPayload tag arity z q z goal run
  intro β j Δ fs keep len shape _
  exact use β j Δ fs keep len shape

private theorem openPair (tag arity : Nat) (rest : Program 2) (q r : OTerm α) (goal : Formula α)
    (accepted : D B Γ (Accepted (conjunction (atEndpoint (header tag arity) 0)
      (conjunction (atEndpoint (header 5 5) 1) rest)) q r))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fs gs : List (OTerm β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → fs.length = arity → gs.length = 5 →
      D B Δ (eqn (q.relabel j) (packedEndpoint tag fs)) →
      D B Δ (eqn (r.relabel j) (packedEndpoint 5 gs)) →
      D B Δ (Accepted (conjunction (atEndpoint (header tag arity) 0)
        (conjunction (atEndpoint (header 5 5) 1) rest)) (packedEndpoint tag fs) (packedEndpoint 5 gs)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let xs : Fin 2 → OTerm α := ![q,r]
  let L := atEndpoint (header tag arity) 0
  let R := atEndpoint (header 5 5) 1
  let P := conjunction L (conjunction R rest)
  have reports := conjunctionRecover L (conjunction R rest) xs accepted
  have left := atEndpointRecover (header tag arity) 0 xs (suc z) (andL reports)
  have right := atEndpointRecover (header 5 5) 1 xs (suc z)
    (andL (conjunctionRecover R rest xs (andR reports)))
  apply openNode tag arity q goal left
  intro β j Δ fs keep len qo
  have other := moveReport j Δ keep (header 5 5) (suc z) r right
  simp only [sucRelabel,zRelabel] at other
  apply openNode 5 5 (r.relabel j) (goal.relabel j) other
  intro γ k Ω gs stay length ro
  let ren := k ∘ j
  have all (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
  let qs := q.relabel ren
  let rs := r.relabel ren
  let fields := fs.map (fun x => x.relabel k)
  have first : D B Ω (eqn qs (packedEndpoint tag fields)) := by
    simpa only [qs,fields,ren,eqnRelabel,packedEndpoint,rawConsRename,numeralRename,
      packedBodyRename,Term.relabel_relabel] using renameInto qo k Ω stay
  have second : D B Ω (eqn rs (packedEndpoint 5 gs)) := by
    simpa only [rs,ren,Term.relabel_relabel] using ro
  have hit : D B Ω (Accepted P qs rs) := by
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,P,L,R,qs,rs]
      using renameInto accepted ren Ω all
  have ready := exchangeImagePairTape P qs rs (packedEndpoint tag fields) (packedEndpoint 5 gs)
    (suc z) first second hit
  have done := use γ ren Ω fields gs all (by simpa only [fields,List.length_map] using len) length
    first second ready
  simpa only [ren,formulaRelabelComposition] using done

private theorem equalThen {x y z' : OTerm α} (one : D B Γ (eqn x y)) (two : D B Γ (eqn y z')) :
    D B Γ (eqn x z') :=
  ⟨ID1Completion.InternalTagArithmeticSupportProof.trans one.some two.some⟩

private theorem ordinary (Decl : Program 1) (q r : OTerm α) (goal : Formula α)
    (atPair : D B Γ (Accepted (statAtomicOrdinary Decl) q r))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored stamp bs : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (markInput head bs)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored stamp bs z)) →
      D B Δ (unary Decl stored head) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply openPair 4 2 _ q r goal atPair
  intro β j Δ fs gs keep len rightLen left right packed
  rcases fs with _ | ⟨f,_ | ⟨bs,_ | ⟨h,more⟩⟩⟩ <;> simp at len
  rcases gs with _ | ⟨g,_ | ⟨ty,_ | ⟨stamp,_ | ⟨args,_ | ⟨extra,_ | ⟨h,more⟩⟩⟩⟩⟩⟩ <;> simp at rightLen
  have fields := exact_StatAtomicOrdinaryFields Decl B β Δ f bs g ty stamp args extra packed
  have same := exact_PackedEndpointCongruence B β Δ 5 [g,ty,stamp,args,extra] [f,ty,stamp,bs,z]
    (.cons (fields.1.map symm) (.cons ⟨refl ty⟩ (.cons ⟨refl stamp⟩
      (.cons (fields.2.2.1.map symm) (.cons fields.2.2.2 .nil)))))
  exact use β j Δ f ty stamp bs keep left (equalThen right same) fields.2.1

private theorem lower (q r : OTerm α) (goal : Formula α)
    (atPair : D B Γ (Accepted statAtomicNumbered q r))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored low high bs es : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput head stored high bs es)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored low bs es)) →
      D B Δ (ID1Completion.InternalOriginalOrderSyntaxProof.ltF low high) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply openPair 5 5 _ q r goal atPair
  intro β j Δ fs gs keep len rightLen left right packed
  rcases fs with _ | ⟨f,_ | ⟨ty,_ | ⟨high,_ | ⟨bs,_ | ⟨es,_ | ⟨h,more⟩⟩⟩⟩⟩⟩ <;> simp at len
  rcases gs with _ | ⟨g,_ | ⟨written,_ | ⟨low,_ | ⟨args,_ | ⟨extra,_ | ⟨h,more⟩⟩⟩⟩⟩⟩ <;> simp at rightLen
  have fields := exact_StatAtomicNumberedFields B β Δ f ty high bs es g written low args extra packed
  have same := exact_PackedEndpointCongruence B β Δ 5 [g,written,low,args,extra] [f,ty,low,bs,es]
    (.cons (fields.1.map symm) (.cons (fields.2.1.map symm) (.cons ⟨refl low⟩
      (.cons (fields.2.2.2.1.map symm) (.cons (fields.2.2.2.2.map symm) .nil)))))
  exact use β j Δ f ty low high bs es keep left (equalThen right same) fields.2.2.1

set_option maxHeartbeats 700000 in
theorem exact_OpenStatTerminalAtoms : OpenStatTerminalAtoms := by
  intro Decl B α Γ q r goal terminal mark dec
  let p := Accepted (statAtomicOrdinary Decl) q r
  let t := Accepted statAtomicNumbered q r
  obtain ⟨choices⟩ := terminal
  have ordinaryCase : Derivation B Γ (p.imp goal) := by
    apply Derivation.implicationIntroduction
    apply Nonempty.some
    apply ordinary Decl q r goal (Γ := p :: Γ) ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ h stored stamp bs keep left right decl
    exact mark β j Δ h stored stamp bs (fun f mem => keep f (List.mem_cons_of_mem _ mem)) left right decl
  have numberedCase : Derivation B Γ (t.imp goal) := by
    apply Derivation.implicationIntroduction
    apply Nonempty.some
    apply lower q r goal (Γ := t :: Γ) ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ h stored low high bs es keep left right lt
    exact dec β j Δ h stored low high bs es (fun f mem => keep f (List.mem_cons_of_mem _ mem)) left right lt
  exact ⟨disjunctionElimination choices ordinaryCase numberedCase⟩

#print axioms exact_OpenStatTerminalAtoms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
