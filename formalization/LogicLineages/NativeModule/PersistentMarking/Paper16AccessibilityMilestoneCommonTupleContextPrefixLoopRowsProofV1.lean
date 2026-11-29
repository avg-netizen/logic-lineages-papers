module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSuccessorIntroductionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue recursionZeroValue valueUnique outputTransport programRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalRecursionGraphSuccessorIntroductionProof (recursionSuccessorIntroduction)
open ID1Completion.InternalNumericIteration (repeatProgram repeatStep repeatGraph)
open ID1Completion.InternalNumericIterationSupportProof (repeatSuccRecover)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop tickStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne pairedPrefix)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem oneCons (a : OTerm α) : (Fin.cons a Fin.elim0 : Fin 1 → OTerm α) = ![a] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl
private theorem twoCons (a b : OTerm α) : (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
private theorem threeCons (a b c : OTerm α) :
    (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → OTerm α) = ![a,b,c] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
private theorem fourCons (a b c d : OTerm α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → OTerm α) = ![a,b,c,d] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i
private theorem frontSmall (a b : OTerm α) : (Fin.cons a (![b] : Fin 1 → OTerm α) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
private theorem frontOne (a b c : OTerm α) : (Fin.cons a (![b,c] : Fin 2 → OTerm α) : Fin 3 → OTerm α) = ![a,b,c] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
private theorem frontTwo (a b c d : OTerm α) :
    (Fin.cons a (Fin.cons b (![c,d] : Fin 2 → OTerm α)) : Fin 4 → OTerm α) = ![a,b,c,d] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i
private theorem tickProgramEq : repeatProgram skipOne = tickLoop skipOne := rfl

private theorem tickAfter (count prev out seed : OTerm α)
    (prior : D B Γ (programGraph (tickLoop skipOne) prev ![count,seed]))
    (whole : D B Γ (programGraph (tickLoop skipOne) out ![suc count,seed])) :
    D B Γ (programGraph skipOne out ![prev]) := by
  have first : D B Γ (repeatGraph skipOne prev count seed) := by
    simpa only [repeatGraph,tickProgramEq,twoCons] using prior
  have last : D B Γ (repeatGraph skipOne out (suc count) seed) := by
    simpa only [repeatGraph,tickProgramEq,twoCons] using whole
  simpa only [oneCons] using repeatSuccRecover skipOne count prev out seed first last

private theorem prefixZero (left right : OTerm α) :
    D B Γ (programGraph pairedPrefix (rawCons left right) ![z,left,right]) := by
  have initial : D B Γ (programGraph (consOf (.projection 0) (.projection 1)) (rawCons left right) ![left,right]) := consOfGraph (.projection 0) (.projection 1) left right ![left,right]
    (projectionValue 0 ![left,right]) (projectionValue 1 ![left,right])
  simpa only [pairedPrefix,frontOne] using
    recursionZeroValue (consOf (.projection 0) (.projection 1))
      (.composition skipOne (fun _ : Fin 1 => .projection 1)) (rawCons left right) ![left,right] initial

private theorem prefixNext (count left right prev out : OTerm α)
    (prior : D B Γ (programGraph pairedPrefix prev ![count,left,right]))
    (step : D B Γ (programGraph skipOne out ![prev])) :
    D B Γ (programGraph pairedPrefix out ![suc count,left,right]) := by
  let f : Program 2 := consOf (.projection 0) (.projection 1)
  let g : Program 4 := .composition skipOne (fun _ : Fin 1 => .projection 1)
  have atStep : D B Γ (programGraph g out ![count,prev,left,right]) := by
    apply compositionValue skipOne (fun _ : Fin 1 => .projection 1) out ![count,prev,left,right] ![prev] step
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 ![count,prev,left,right]
  have previous : D B Γ (programGraph (.recursion f g) prev (Fin.cons count ![left,right])) := by
    simpa only [f,g,pairedPrefix,frontOne] using prior
  have next : D B Γ (programGraph g out (Fin.cons count (Fin.cons prev ![left,right]))) := by
    simpa only [frontTwo] using atStep
  have actual : D B Γ (programGraph (.recursion f g) out (Fin.cons (suc count) ![left,right])) := by
    unfold programGraph at previous next ⊢
    exact recursionSuccessorIntroduction (n := 2) Γ (OrdinaryArithmetic.graphFormula f)
      (OrdinaryArithmetic.graphFormula g) out count prev ![left,right] previous next
  simpa only [f,g,pairedPrefix,frontOne] using actual

theorem prefixBaseRow : D B Γ (prefixRow z) := by
  apply prefixRowIntro z
  intro β j Δ left right out keep
  rw [zRelabel]
  let source := programGraph (tickLoop skipOne) out ![z,rawCons left right]
  have result : D B (source :: Δ) (programGraph pairedPrefix out ![z,left,right]) := by
    have atZero : D B (source :: Δ) (programGraph (tickLoop skipOne) (rawCons left right) ![z,rawCons left right]) := by
      simpa only [tickLoop,tickStep,frontSmall] using
        recursionZeroValue (.projection 0) (tickStep skipOne) (rawCons left right) ![rawCons left right]
          (projectionValue 0 ![rawCons left right])
    have equal := valueUnique (tickLoop skipOne) out (rawCons left right) ![z,rawCons left right]
      (show D B (source :: Δ) source from ⟨Derivation.hypothesis List.mem_cons_self⟩) atZero
    exact outputTransport pairedPrefix (rawCons left right) out ![z,left,right] (equal.map symm) (prefixZero left right)
  obtain ⟨d⟩ := result
  exact ⟨Derivation.implicationIntroduction d⟩

theorem prefixSuccRow (count : OTerm α) (earlier : D B Γ (prefixRow count)) :
    D B Γ (prefixRow (suc count)) := by
  apply prefixRowIntro (suc count)
  intro β j Δ left right out keep
  rw [sucRelabel]
  let n := count.relabel j
  let source := programGraph (tickLoop skipOne) out ![suc n,rawCons left right]
  let goal := programGraph pairedPrefix out ![suc n,left,right]
  have row : D B (source :: Δ) (prefixRow n) := by
    have h := renameInto earlier j (source :: Δ) (fun f mem => List.mem_cons_of_mem _ (keep f mem))
    rw [prefixRowRename] at h
    exact h
  have result : D B (source :: Δ) goal := by
    apply programCases (tickLoop skipOne) ![n,rawCons left right] goal
    intro γ k Ω prev stay prior
    simp only [programRename,binaryInputsRename,rawConsRename] at prior
    simp only [goal,programRename,tripleInputsRename,sucRelabel]
    have moved := renameInto row k Ω stay
    rw [prefixRowRename] at moved
    obtain ⟨rule⟩ := prefixRowUse (n.relabel k) (left.relabel k) (right.relabel k) prev moved
    have previous : D B Ω (programGraph pairedPrefix prev ![n.relabel k,left.relabel k,right.relabel k]) :=
      ⟨Derivation.implicationElimination rule (Classical.choice prior)⟩
    have full := renameInto (show D B (source :: Δ) source from ⟨Derivation.hypothesis List.mem_cons_self⟩) k Ω stay
    simp only [source,programRename,binaryInputsRename,sucRelabel,rawConsRename] at full
    have tick := tickAfter (n.relabel k) prev (out.relabel k)
      (rawCons (left.relabel k) (right.relabel k)) prior full
    exact prefixNext (n.relabel k) (left.relabel k) (right.relabel k) prev (out.relabel k) previous tick
  obtain ⟨d⟩ := result
  exact ⟨Derivation.implicationIntroduction d⟩
#print axioms prefixBaseRow
#print axioms prefixSuccRow
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopRowsProofV1
