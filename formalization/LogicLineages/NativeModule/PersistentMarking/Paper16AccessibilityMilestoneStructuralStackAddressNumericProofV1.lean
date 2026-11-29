module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowFieldProgramProof
import LogicLineages.PersistentMarking.NumberedWindowMarkRootProgramProof
import LogicLineages.PersistentMarking.NumberedWindowPositivePathParserPrograms
import LogicLineages.PersistentMarking.NumberedWindowRegistryPairCalibration
import LogicLineages.PersistentMarking.NumberedWindowHeadDeclarationPrograms
import LogicLineages.ComputabilityKnowledge.GorbowRegistryDecoderProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof

/-! Exact PR compiler for typed stack and lexical contexts.
Target SHA-256 `e48b918b44fcdce2d621048029d83c3935556bfdc57b2b7945012f6cc21d84c2`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressNumericProofV1

open LogicLineages.ComputabilityKnowledge List.Vector
open NumberedWindowFieldAlgorithm (unpack unpackNode)
open NumberedWindowMarkRootProgramProof (readPrim)
open NumberedWindowPositivePathParserPrograms (equalPrim)
open NumberedWindowHeadDeclarationPrograms (arrowPrim)
open Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1

private theorem unpackPrim : Primrec unpack := by
  apply Primrec.encode_iff.mp
  exact (GorbowPRProgram.Proof.unaryCorrespondence _).mpr NumberedWindowFieldProgramProof.fields.2

private theorem decodePredPrim : Primrec (fun n => NumberedWindowPairAlgorithm.decode (Nat.pred n)) := by
  have raw : Primrec NumberedWindowPairAlgorithm.decode :=
    GorbowRegistryDecoderProof.uniformPrograms.2.1.of_eq
      (fun n => (congrFun NumberedWindowRegistryPairCalibration.decode n).symm)
  exact raw.comp Primrec.pred

private theorem entryResultPrim : Primrec entryResult :=
  Primrec.option_getD.comp
    (Primrec.option_map decodePredPrim
      (Primrec.fst.comp Primrec.snd : Primrec (fun p : Nat × (Nat × Nat) => p.2.1)).to₂)
    (Primrec.const 0)

private abbrev NodeInput := (Nat × (Nat × Nat)) × (Nat × List Nat)

private theorem nodeFitsPrim : Primrec (fun p : NodeInput =>
    p.2.1 == 3 && p.2.2.length == 3 && p.2.2.getD 0 0 == p.1.1 &&
      p.2.2.getD 1 0 == p.1.2.1) := by
  have tag : Primrec (fun p : NodeInput => p.2.1) := Primrec.fst.comp Primrec.snd
  have fields : Primrec (fun p : NodeInput => p.2.2) := Primrec.snd.comp Primrec.snd
  have ctx : Primrec (fun p : NodeInput => p.1.1) := Primrec.fst.comp Primrec.fst
  have ty : Primrec (fun p : NodeInput => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let slot (i : Nat) := (Primrec.list_getD 0).comp fields (Primrec.const i)
  have rightTag := equalPrim.comp tag (Primrec.const 3)
  have rightLength := equalPrim.comp (Primrec.list_length.comp fields) (Primrec.const 3)
  have rightContext := equalPrim.comp (slot 0) ctx
  have rightType := equalPrim.comp (slot 1) ty
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp rightTag rightLength) rightContext)
    rightType

private abbrev EntryInput := Nat × Nat
private abbrev EntryView := EntryInput × (Nat × Nat)

private theorem decodedFitsPrim : Primrec (fun p : EntryView =>
    match unpackNode p.2.2 with
    | none => false
    | some (tag, fields) =>
      tag == 3 && fields.length == 3 && fields.getD 0 0 == p.1.1 && fields.getD 1 0 == p.2.1) := by
  let Input := EntryView × (Nat × List Nat)
  have arg : Primrec (fun p : EntryView => p.2.2) := Primrec.snd.comp Primrec.snd
  have target : Primrec (fun p : Input => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pair : Primrec (fun p : Input => p.1.2) := Primrec.snd.comp Primrec.fst
  have value := nodeFitsPrim.comp ((target.pair pair).pair Primrec.snd)
  apply (Primrec.option_getD.comp
    (Primrec.option_map (readPrim.comp arg) value.to₂) (Primrec.const false)).of_eq
  rintro ⟨q, t, a⟩
  cases unpackNode a with
  | none => rfl
  | some p => cases p; rfl

private theorem entryFitsPrim : Primrec₂ contextEntryFits := by
  have test := Primrec.option_getD.comp
    (Primrec.option_map (decodePredPrim.comp (Primrec.snd : Primrec (Prod.snd : EntryInput → Nat)))
      decodedFitsPrim.to₂) (Primrec.const false)
  apply (Primrec.ite
    (Primrec.eq.comp (Primrec.snd : Primrec (Prod.snd : EntryInput → Nat)) (Primrec.const 0))
    (Primrec.const false) test).of_eq
  rintro ⟨ctx,b⟩
  by_cases hz : b = 0
  · simp [contextEntryFits, hz]
  · cases h : NumberedWindowPairAlgorithm.decode b.pred with
    | none => simp only [contextEntryFits, if_neg hz, h, Option.map_none, Option.getD_none]
    | some p =>
      cases p
      simp only [contextEntryFits, if_neg hz, h, Option.map_some, Option.getD_some] <;> rfl

private abbrev PrependInput := Nat × Nat × Option Nat

private theorem contextPrependPrim : Primrec (fun p : PrependInput => contextPrepend p.1 p.2.1 p.2.2) := by
  let Input := PrependInput × Nat
  have target : Primrec (fun p : PrependInput => p.1) := Primrec.fst
  have entry : Primrec (fun p : PrependInput => p.2.1) := Primrec.fst.comp Primrec.snd
  have rest : Primrec (fun p : PrependInput => p.2.2) := Primrec.snd.comp Primrec.snd
  have binder := entryResultPrim.comp (entry.comp (Primrec.fst : Primrec (Prod.fst : Input → PrependInput)))
  have push := arrowPrim.comp binder (Primrec.snd : Primrec (Prod.snd : Input → Nat))
  exact Primrec.ite
    (Primrec.eq.comp (entryFitsPrim.comp target entry) (Primrec.const true))
    (Primrec.option_map rest push.to₂) (Primrec.const none)

private theorem extensionPrim : Primrec₂ contextExtension := by
  let Input := (Nat × Nat) × List Nat
  let Step := Input × Nat × Option Nat
  have raw : Primrec (fun p : Nat × Nat => p.1) := Primrec.fst
  have target : Primrec (fun p : Input => p.1.2) := Primrec.snd.comp Primrec.fst
  have entries : Primrec (fun p : Input => p.2) := Primrec.snd
  have push : Primrec (fun p : Step => contextPrepend p.1.1.2 p.2.1 p.2.2) :=
    contextPrependPrim.comp ((target.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind (unpackPrim.comp raw)
    (Primrec.list_foldr entries (Primrec.option_some.comp target) push.to₂).to₂

theorem exact_ConcreteStackContextProgram : ConcreteStackContextProgram := by
  let Input := List.Vector Nat 3
  have e : Primrec (fun v : Input => v.head) := Primrec.vector_head
  have c : Primrec (fun v : Input => v.tail.head) := Primrec.vector_head.comp Primrec.vector_tail
  have d : Primrec (fun v : Input => v.tail.tail.head) :=
    Primrec.vector_head.comp (Primrec.vector_tail.comp Primrec.vector_tail)
  have condition := Primrec.eq.comp (extensionPrim.comp e d) (Primrec.option_some.comp c)
  have computes : Primrec (fun v : Input => stackContextTest v.head v.tail.head v.tail.tail.head) := by
    apply (Primrec.ite condition (Primrec.const 1) (Primrec.const 0)).of_eq
    intro v
    by_cases h : contextExtension v.head v.tail.tail.head = some v.tail.head
    · simp [stackContextTest, h]
    · cases result : (contextExtension v.head v.tail.tail.head == some v.tail.head)
      · simp [stackContextTest, h, result]
      · exact (h (beq_iff_eq.mp result)).elim
  obtain ⟨p, check⟩ := GorbowPRProgram.Proof.allPrimitiveFunctions 3 _ computes
  exact ⟨p, fun e c d => check (e ::ᵥ c ::ᵥ d ::ᵥ nil)⟩

#print axioms exact_ConcreteStackContextProgram

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressNumericProofV1
