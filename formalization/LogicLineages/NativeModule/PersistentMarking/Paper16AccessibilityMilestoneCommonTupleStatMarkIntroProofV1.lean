module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkPrefixRunProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen b2cede9f82d6bf18a95ca052740712bdb62dcbc4fc8c86391266591880ef9cbd.
Introduce the exact original scan at the source raw code q, with its true
object-arithmetic prefix bound. No additional fuel premise survives. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consDestruction)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc addSucc)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel ltF)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted either)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptLeft eitherAcceptRight)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (onStatPair statPeelPair statPeelIterate)
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatMarkIntroSyntaxProofV1 (terminalRename)
open Paper16AccessibilityMilestoneCommonTupleStatMarkPrefixRunProofV1 (exact_OpenStatPeelPrefixRunExtra)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeProofV1 (exact_OpenPoolLengthCodeBound)
open Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsProofV1 (exact_OpenStatPrefixCodeBound)
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private theorem oneTape {T : Type} (a : T) :
    (Fin.cons a Fin.elim0 : Fin 1 → T) = ![a] := by
  funext i
  obtain rfl := Fin.eq_zero i
  rfl
private theorem consTape {T : Type} (a b : T) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → T) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem terminalAccept (Decl : Program 1) (a b : OTerm α)
    (terminal : D B Γ (statTerminalPair Decl a b)) :
    D B Γ (Accepted (either (statAtomicOrdinary Decl) statAtomicNumbered) a b) := by
  let p := Accepted (statAtomicOrdinary Decl) a b
  let q := Accepted statAtomicNumbered a b
  have left := eitherAcceptLeft (B:=B) (Γ:=p :: Γ) (statAtomicOrdinary Decl) statAtomicNumbered
    (show D B (p :: Γ) p from ⟨Derivation.hypothesis List.mem_cons_self⟩)
  have right := eitherAcceptRight (B:=B) (Γ:=q :: Γ) (statAtomicOrdinary Decl) statAtomicNumbered
    (show D B (q :: Γ) q from ⟨Derivation.hypothesis List.mem_cons_self⟩)
  exact ⟨disjunctionElimination terminal.some
    (Derivation.implicationIntroduction left.some) (Derivation.implicationIntroduction right.some)⟩

private theorem finish (Decl : Program 1) (q r a b start stop : OTerm α)
    (cells : D B Γ (consGraph start q r)) (terminalCell : D B Γ (consGraph stop a b))
    (walk : D B Γ (programGraph statPeelIterate stop ![q,start]))
    (terminal : D B Γ (statTerminalPair Decl a b)) : D B Γ (Accepted (statMarkPair Decl) q r) := by
  let xs : Fin 2 → OTerm α := ![q,r]
  have peel : D B Γ (programGraph statPeelPair stop xs) := by
    apply compositionValue statPeelIterate ![.projection 0,consCode] stop xs ![q,start] walk
    intro i
    rw [← consTape (.projection 0 : Program 2) consCode,← consTape q start]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun n => Fin.elim0 n) k) i
    · exact projectionValue 0 xs
    · change D B Γ (programGraph consCode start xs)
      simpa only [consGraph,consTape,xs] using cells
  let atom := either (statAtomicOrdinary Decl) statAtomicNumbered
  have views := consDestruction stop a b terminalCell
  have accepted : D B Γ (programGraph (onStatPair atom) (suc z) ![stop]) := by
    apply compositionValue atom ![headCode,tailCode] (suc z) ![stop] ![a,b] (terminalAccept Decl a b terminal)
    exact fun i => Fin.cases (andL views) (Fin.cases (andL (andR views)) (fun j => Fin.elim0 j)) i
  apply compositionValue (onStatPair atom) ![statPeelPair] (suc z) xs ![stop] accepted
  intro i
  obtain rfl := Fin.eq_zero i
  exact peel

private theorem fromSurplus (Decl : Program 1) (binders q r a b count extra : OTerm α)
    (qwrap : D B Γ (statLambdaWrapGraph q binders a)) (rwrap : D B Γ (statLambdaWrapGraph r binders b))
    (counted : D B Γ (unary poolLength count binders)) (terminal : D B Γ (statTerminalPair Decl a b))
    (fuel : D B Γ (eqn (add count extra) q)) : D B Γ (Accepted (statMarkPair Decl) q r) := by
  apply programCases consCode ![q,r] _
  intro β j Δ start keep startMade
  rw [binaryInputsRename] at startMade
  apply programCases consCode ![a.relabel j,b.relabel j] _
  intro γ k Ω stop stay stopMade
  rw [binaryInputsRename] at stopMade
  let ren := k ∘ j
  have move {f : Formula α} (proof : D B Γ f) : D B Ω (f.relabel ren) := by
    simpa only [ren,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
      using renameInto (renameInto proof j Δ keep) k Ω stay
  have q' := move qwrap
  have r' := move rwrap
  rw [statLambdaWrapRename] at q' r'
  have n' := move counted
  rw [unaryRename] at n'
  have t' := move terminal
  rw [terminalRename] at t'
  have f' := move fuel
  rw [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel,addRelabel] at f'
  have startCell : D B Ω (consGraph (start.relabel k) (q.relabel ren) (r.relabel ren)) := by
    simpa only [consGraph,consTape,programRename,binaryInputsRename,ren,Term.relabel_relabel]
      using renameInto startMade k Ω stay
  have stopCell : D B Ω (consGraph stop (a.relabel ren) (b.relabel ren)) := by
    simpa only [consGraph,consTape,ren,Term.relabel_relabel] using stopMade
  have walk := exact_OpenStatPeelPrefixRunExtra Decl B γ Ω (binders.relabel ren)
    (q.relabel ren) (r.relabel ren) (a.relabel ren) (b.relabel ren) (count.relabel ren) (extra.relabel ren)
    (start.relabel k) stop q' r' n' t' startCell stopCell
  have exactFuel : D B Ω (programGraph statPeelIterate stop ![q.relabel ren,start.relabel k]) := by
    apply inputsTransport statPeelIterate stop _ _ _ walk
    exact fun i => Fin.cases f' (Fin.cases ⟨refl _⟩ (fun j => Fin.elim0 j)) i
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
  simpa only [Accepted,ren,Term.relabel_relabel] using
    finish Decl (q.relabel ren) (r.relabel ren) (a.relabel ren) (b.relabel ren) (start.relabel k) stop
      startCell stopCell exactFuel t'

set_option maxHeartbeats 1200000 in
theorem exact_OpenStatMarkPairFromPrefix : OpenStatMarkPairFromPrefix := by
  intro Decl B α Γ binders q r a b qwrap rwrap terminal
  apply programCases poolLength ![binders] _
  intro β j Δ count keep counted
  simp only [NumberedWindowInternalSparseDecodeSyntaxProof.unaryInputsRename] at counted
  have countReport : D B Δ (unary poolLength count (binders.relabel j)) := by
    simpa only [unary,oneTape] using counted
  have q' := renameInto qwrap j Δ keep
  have r' := renameInto rwrap j Δ keep
  rw [statLambdaWrapRename] at q' r'
  have t' := renameInto terminal j Δ keep
  rw [terminalRename] at t'
  have prefixBound := exact_OpenStatPrefixCodeBound B β Δ (binders.relabel j) (a.relabel j) (q.relabel j) q'
  have countBound := exact_OpenPoolLengthCodeBound B β Δ (binders.relabel j) count countReport
  have bounded := weakTrans count (binders.relabel j) (q.relabel j) countBound prefixBound
  apply orderCases Δ count (suc (q.relabel j)) _ bounded
  intro γ k Ω extra stay size
  rw [sucRelabel] at size
  have fuel : D B Ω (eqn (add (count.relabel k) extra) ((q.relabel j).relabel k)) :=
    ⟨cancelSuc (trans (symm (addSucc (count.relabel k) extra)) size.some)⟩
  have q'' := renameInto q' k Ω stay
  have r'' := renameInto r' k Ω stay
  rw [statLambdaWrapRename] at q'' r''
  have t'' := renameInto t' k Ω stay
  rw [terminalRename] at t''
  have n'' := renameInto countReport k Ω stay
  rw [unaryRename] at n''
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
  exact fromSurplus Decl ((binders.relabel j).relabel k) ((q.relabel j).relabel k)
    ((r.relabel j).relabel k) ((a.relabel j).relabel k) ((b.relabel j).relabel k)
    (count.relabel k) extra q'' r'' n'' t'' fuel
#print axioms exact_OpenStatMarkPairFromPrefix
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatMarkIntroProofV1
