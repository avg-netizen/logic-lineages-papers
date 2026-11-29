module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowFieldProgramProof
import LogicLineages.PersistentMarking.NumberedWindowHeadDeclarationPrograms
import LogicLineages.PersistentMarking.NumberedWindowMarkRootProgramProof
import LogicLineages.PersistentMarking.NumberedWindowRegistryPairCalibration
import LogicLineages.PersistentMarking.NumberedWindowShiftProgramProof
import LogicLineages.PersistentMarking.NumberedWindowShiftStepPrograms
import LogicLineages.ComputabilityKnowledge.GorbowRegistryDecoderProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof

/-! Compiler for the raw stack algorithm, target SHA-256
`78bdaf3a46feddc50fac9bac86de1d1ad7861b5251853371a4f05672b572990b`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawProofV1

open LogicLineages.ComputabilityKnowledge List.Vector
open NumberedWindowFieldAlgorithm (unpack unpackNode packNode)
open NumberedWindowMarkRootProgramProof (nodePrim readPrim)
open NumberedWindowShiftAlgorithm (Table Row)
open NumberedWindowShiftStepPrograms (argsNextPrim termPartsPrim)
open Paper16AccessibilityMilestoneStructuralStackRawTargetsV1

private theorem unpackPrim : Primrec unpack := by
  apply Primrec.encode_iff.mp
  exact (GorbowPRProgram.Proof.unaryCorrespondence _).mpr NumberedWindowFieldProgramProof.fields.2

private theorem entryPrim : Primrec entryAddress := by
  have decode : Primrec NumberedWindowPairAlgorithm.decode :=
    GorbowRegistryDecoderProof.uniformPrograms.2.1.of_eq
      (fun n => (congrFun NumberedWindowRegistryPairCalibration.decode n).symm)
  exact Primrec.option_getD.comp
    (Primrec.option_map (decode.comp Primrec.pred)
      (Primrec.snd.comp Primrec.snd : Primrec (fun p : Nat × (Nat × Nat) => p.2.2)).to₂)
    (Primrec.const 0)

private theorem addressRawPrim : Primrec addressRaw :=
  (Primrec.list_getD 0).comp
    (Primrec.option_getD.comp
      (Primrec.option_map readPrim
        (Primrec.snd.comp Primrec.snd : Primrec (fun p : Nat × (Nat × List Nat) => p.2.2)).to₂)
      (Primrec.const []))
    (Primrec.const 2)

private theorem valuesPrim : Primrec rawValues := by
  let entries : Primrec (fun n => (unpack n).getD []) :=
    Primrec.option_getD.comp unpackPrim (Primrec.const [])
  exact Primrec.list_map entries ((addressRawPrim.comp entryPrim).comp Primrec.snd).to₂

private abbrev BoundInput := List Nat × Nat × Nat × Nat

private theorem boundPrim : Primrec (fun p : BoundInput =>
    boundRaw p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let V : BoundInput → List Nat := Prod.fst
  let D : BoundInput → Nat := fun p => p.2.1
  let T : BoundInput → Nat := fun p => p.2.2.1
  let I : BoundInput → Nat := fun p => p.2.2.2
  have values : Primrec V := Primrec.fst
  have depth : Primrec D := Primrec.fst.comp Primrec.snd
  have ty : Primrec T := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have index : Primrec I := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have count := Primrec.list_length.comp values
  have relative := Primrec.nat_sub.comp index depth
  have found := (Primrec.list_getD 0).comp values relative
  have lifted := NumberedWindowShiftProgramProof.outputPrim.comp
    (depth.pair ((Primrec.const 0).pair found))
  have hit := Primrec.option_getD.comp (Primrec.fst.comp lifted) (Primrec.const 0)
  let node (j : BoundInput → Nat) (pj : Primrec j) :
      Primrec (fun p : BoundInput => packNode 1 [T p,j p]) :=
    nodePrim.comp (Primrec.const 1)
      (Primrec.list_cons.comp ty (Primrec.list_cons.comp pj (Primrec.const [])))
  exact Primrec.ite (Primrec.nat_lt.comp index depth) (node I index)
    (Primrec.ite (Primrec.nat_lt.comp relative count) hit
      (node (fun p => I p - (V p).length) (Primrec.nat_sub.comp index count)))

private abbrev PartsInput := Table × List Nat × Nat × (Nat × List Nat)

private theorem partsPrim : Primrec (fun p : PartsInput =>
    stackParts p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have fs : Primrec (fun p : PartsInput => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have tag : Primrec (fun p : PartsInput => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have values : Primrec (fun p : PartsInput => p.2.1) := Primrec.fst.comp Primrec.snd
  have depth : Primrec (fun p : PartsInput => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have table : Primrec (fun p : PartsInput => p.1) := Primrec.fst
  have parts : Primrec (fun p : PartsInput => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let field (i : Nat) := (Primrec.list_getD 0).comp fs (Primrec.const i)
  have current := boundPrim.comp (values.pair (depth.pair ((field 0).pair (field 1))))
  have other := termPartsPrim.comp
    (((Primrec.const 0).pair ((Primrec.const 0).pair (depth.pair table))).pair parts)
  exact Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) current other

private abbrev StepInput := List Nat × Nat × Nat × Table

private theorem stepPrim : Primrec (fun p : StepInput =>
    stackStep p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := StepInput × (Nat × List Nat)
  have values : Primrec (fun p : E => p.1.1) := Primrec.fst.comp Primrec.fst
  have offset : Primrec (fun p : E => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have table : Primrec (fun p : E => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have raw : Primrec (fun p : StepInput => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have step := partsPrim.comp (table.pair (values.pair (offset.pair Primrec.snd)))
  have tm := Primrec.option_getD.comp (Primrec.option_map (readPrim.comp raw) step.to₂)
    (Primrec.const 0)
  exact tm.pair (argsNextPrim.comp Primrec.snd)

private abbrev Params := List Nat × Nat
private abbrev Layer := Params × Nat × Table

private theorem layerPrim : Primrec (fun p : Layer =>
    (List.range (p.1.2+1)).map (fun offset => stackStep p.1.1 offset p.2.1 p.2.2)) := by
  let Input := Layer × Nat
  have size : Primrec (fun p : Layer => p.1.2) := Primrec.snd.comp Primrec.fst
  have values : Primrec (fun p : Input => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have data : Primrec (fun p : Input => p.1.2) := Primrec.snd.comp Primrec.fst
  have step := stepPrim.comp (values.pair (Primrec.snd.pair data))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp size)) step.to₂

private theorem tablePrim : Primrec₂ (fun (p : Params) n => stackTable p.1 p.2 n) := by
  have step : Primrec₂ (fun (p : Params) (x : Nat × Table) =>
      x.2 ++ [(List.range (p.2+1)).map (fun offset => stackStep p.1 offset x.1 x.2)]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp layerPrim (Primrec.const []))
  apply (Primrec.nat_rec (Primrec.const ([] : Table)) step).of_eq
  intro p n
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ ++ [_] = _
    simp only [stackTable, ← ih]

private def topTable (p : Params) : Table := stackTable p.1 p.2 p.2

private theorem topTablePrim : Primrec topTable :=
  tablePrim.comp (Primrec.id : Primrec (fun p : Params => p))
    (Primrec.snd : Primrec (fun p : Params => p.2))

private def topInput (p : Params) : StepInput :=
  (p.1, 0, p.2, topTable p)

set_option maxHeartbeats 600000 in
private theorem topInputPrim : Primrec topInput := by
  have values : Primrec (fun p : Params => p.1) := Primrec.fst
  have raw : Primrec (fun p : Params => p.2) := Primrec.snd
  have input : Primrec (fun p : Params => ((p.1, 0, p.2, topTable p) : StepInput)) :=
    values.pair ((Primrec.const 0).pair (raw.pair topTablePrim))
  exact input

private theorem rawPrim : Primrec₂ rawInstance := by
  have row := stepPrim.comp topInputPrim
  have result : Primrec (fun p : Params => (stackStep (topInput p).1
      (topInput p).2.1 (topInput p).2.2.1 (topInput p).2.2.2).1) :=
    Primrec.fst.comp row
  exact result.of_eq (fun _ => rfl)

theorem exact_ConcreteRawStackProgram : ConcreteRawStackProgram := by
  have stack : Primrec (fun v : List.Vector Nat 2 => v.head) := Primrec.vector_head
  have raw : Primrec (fun v : List.Vector Nat 2 => v.tail.head) :=
    Primrec.vector_head.comp Primrec.vector_tail
  obtain ⟨p, checked⟩ := GorbowPRProgram.Proof.allPrimitiveFunctions 2 _
    (rawPrim.comp (valuesPrim.comp stack) raw)
  exact ⟨p, fun e q => checked (e ::ᵥ q ::ᵥ nil)⟩

#print axioms exact_ConcreteRawStackProgram

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawProofV1
