module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMaxAlgebraProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Interchange two consecutive measured list entries by recovering the
actual addition and maximum tapes of the dense fold. The argument follows
the original MergeInterchange proof, using the current small physical AST. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInterchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2 leftOf rightOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof
  (unaryValue unaryRecover binaryValue binaryRecover pairLeft pairRight reconstructPair)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsSupportProof (additionValue)
open ID1Completion.InternalAdditionLawsProof (add associativity)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans symm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransport (addOf)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (maximum)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMaxAlgebraProofV1 (exact_OpenMaximumInterchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairTape)

attribute [local irreducible] programGraph
variable {body : Positive (Fin 1)} {alpha : Type} {Delta : List (Formula alpha)}

private theorem densePairAtMaximum (left right ld lw rd rightWidth width out : OTerm alpha)
    (lp : D body Delta (codePair left ld lw)) (rp : D body Delta (codePair right rd rightWidth))
    (maxReport : D body Delta (programGraph maximum width ![lw,rightWidth]))
    (held : D body Delta (programGraph denseMeasureMerge out ![left,right])) :
    D body Delta (codePair out (add ld rd) width) := by
  let tape : Fin 2 → OTerm alpha := ![left,right]
  have lDepth := unaryValue ID1Completion.InternalUnpair.left (.projection 0) ld left tape
    (pairLeft left ld lw lp) (projectionValue 0 tape)
  have lWidth := unaryValue ID1Completion.InternalUnpair.right (.projection 0) lw left tape
    (pairRight left ld lw lp) (projectionValue 0 tape)
  have rDepth := unaryValue ID1Completion.InternalUnpair.left (.projection 1) rd right tape
    (pairLeft right rd rightWidth rp) (projectionValue 1 tape)
  have rWidth := unaryValue ID1Completion.InternalUnpair.right (.projection 1) rightWidth right tape
    (pairRight right rd rightWidth rp) (projectionValue 1 tape)
  have total := binaryValue addition (leftOf (.projection 0)) (leftOf (.projection 1))
    (add ld rd) ld rd tape (additionValue ld rd) lDepth rDepth
  have largest := binaryValue maximum (rightOf (.projection 0)) (rightOf (.projection 1))
    width lw rightWidth tape maxReport lWidth rWidth
  exact binaryRecover pairing (addOf (leftOf (.projection 0)) (leftOf (.projection 1)))
    (.composition maximum ![rightOf (.projection 0),rightOf (.projection 1)])
    out (add ld rd) width tape held total largest

private def sa : Program 3 := .composition InternalUnpair.left (fun _ : Fin 1 => .projection 0)
private def la : Program 3 := .composition InternalUnpair.right (fun _ : Fin 1 => .projection 0)
private def sb : Program 3 := .composition InternalUnpair.left (fun _ : Fin 1 => .projection 1)
private def lb : Program 3 := .composition InternalUnpair.right (fun _ : Fin 1 => .projection 1)
private def sc : Program 3 := .composition InternalUnpair.left (fun _ : Fin 1 => .projection 2)
private def lc : Program 3 := .composition InternalUnpair.right (fun _ : Fin 1 => .projection 2)
private def mbc : Program 3 := .composition maximum ![lb,lc]
private def mac : Program 3 := .composition maximum ![la,lc]
private def ml : Program 3 := .composition maximum ![la,mbc]
private def mr : Program 3 := .composition maximum ![lb,mac]
private def queries : Fin 10 → Program 3 := ![sa,la,sb,lb,sc,lc,mbc,mac,ml,mr]

private theorem recover (a b c : OTerm alpha) (ys : Fin 10 → OTerm alpha)
    (hq : ∀ i, Nonempty (Derivation body Delta (programGraph (queries i) (ys i) ![a,b,c]))) :
    Nonempty (Derivation body Delta (graph2 InternalPairing.pairing a (ys 0) (ys 1))) ∧
    Nonempty (Derivation body Delta (graph2 InternalPairing.pairing b (ys 2) (ys 3))) ∧
    Nonempty (Derivation body Delta (graph2 InternalPairing.pairing c (ys 4) (ys 5))) ∧
    Nonempty (Derivation body Delta (graph2 maximum (ys 6) (ys 3) (ys 5))) ∧
    Nonempty (Derivation body Delta (graph2 maximum (ys 7) (ys 1) (ys 5))) ∧
    Nonempty (Derivation body Delta (graph2 maximum (ys 8) (ys 1) (ys 6))) ∧
    Nonempty (Derivation body Delta (graph2 maximum (ys 9) (ys 3) (ys 7))) := by
  have h0 := unaryRecover InternalUnpair.left (.projection 0) (ys 0) a ![a,b,c] (hq 0) (projectionValue 0 ![a,b,c])
  have h1 := unaryRecover InternalUnpair.right (.projection 0) (ys 1) a ![a,b,c] (hq 1) (projectionValue 0 ![a,b,c])
  have h2 := unaryRecover InternalUnpair.left (.projection 1) (ys 2) b ![a,b,c] (hq 2) (projectionValue 1 ![a,b,c])
  have h3 := unaryRecover InternalUnpair.right (.projection 1) (ys 3) b ![a,b,c] (hq 3) (projectionValue 1 ![a,b,c])
  have h4 := unaryRecover InternalUnpair.left (.projection 2) (ys 4) c ![a,b,c] (hq 4) (projectionValue 2 ![a,b,c])
  have h5 := unaryRecover InternalUnpair.right (.projection 2) (ys 5) c ![a,b,c] (hq 5) (projectionValue 2 ![a,b,c])
  have h6 := binaryRecover maximum lb lc (ys 6) (ys 3) (ys 5) ![a,b,c] (hq 6) (hq 3) (hq 5)
  have h7 := binaryRecover maximum la lc (ys 7) (ys 1) (ys 5) ![a,b,c] (hq 7) (hq 1) (hq 5)
  have h8 := binaryRecover maximum la mbc (ys 8) (ys 1) (ys 6) ![a,b,c] (hq 8) (hq 1) (hq 6)
  have h9 := binaryRecover maximum lb mac (ys 9) (ys 3) (ys 7) ![a,b,c] (hq 9) (hq 3) (hq 7)
  exact ⟨reconstructPair a (ys 0) (ys 1) h0 h1,reconstructPair b (ys 2) (ys 3) h2 h3,
    reconstructPair c (ys 4) (ys 5) h4 h5,h6,h7,h8,h9⟩

private theorem atComponents (a b c sa la sb lb sc lc bc ac left right mbc mac ml mr : OTerm alpha)
    (ha : Nonempty (Derivation body Delta (graph2 InternalPairing.pairing a sa la)))
    (hb : Nonempty (Derivation body Delta (graph2 InternalPairing.pairing b sb lb)))
    (hc : Nonempty (Derivation body Delta (graph2 InternalPairing.pairing c sc lc)))
    (hbc : Nonempty (Derivation body Delta (graph2 denseMeasureMerge bc b c)))
    (hac : Nonempty (Derivation body Delta (graph2 denseMeasureMerge ac a c)))
    (hl : Nonempty (Derivation body Delta (graph2 denseMeasureMerge left a bc)))
    (hr : Nonempty (Derivation body Delta (graph2 denseMeasureMerge right b ac)))
    (hmbc : Nonempty (Derivation body Delta (graph2 maximum mbc lb lc)))
    (hmac : Nonempty (Derivation body Delta (graph2 maximum mac la lc)))
    (hml : Nonempty (Derivation body Delta (graph2 maximum ml la mbc)))
    (hmr : Nonempty (Derivation body Delta (graph2 maximum mr lb mac))) :
    Nonempty (Derivation body Delta (eqn left right)) := by
  have pbc := densePairAtMaximum b c sb lb sc lc mbc bc hb hc hmbc hbc
  have pac := densePairAtMaximum a c sa la sc lc mac ac ha hc hmac hac
  have pl := densePairAtMaximum a bc sa la (add sb sc) mbc ml left ha pbc hml hl
  have pr := densePairAtMaximum b ac sb lb (add sa sc) mac mr right hb pac hmr hr
  have es : Derivation body Delta (eqn (add sa (add sb sc)) (add sb (add sa sc))) :=
    trans (symm (associativity sa sb sc))
      (trans (InternalOriginalOrderProof.congAddRight sc (InternalAdditionCancellationProof.commutativity sa sb))
        (associativity sb sa sc))
  have em := exact_OpenMaximumInterchange la lb lc mbc mac ml mr hmbc hmac hml hmr
  have pls := headTransport InternalPairing.pairing left (add sa (add sb sc)) (add sb (add sa sc))
    (Fin.cons ml Fin.elim0) ⟨es⟩ pl
  have plr := exchangeImagePairTape pairing (add sb (add sa sc)) ml (add sb (add sa sc)) mr left
    ⟨refl (add sb (add sa sc))⟩ em pls
  exact valueUnique InternalPairing.pairing left right ![add sb (add sa sc),mr] plr pr

theorem exact_OpenDenseMeasureInterchange (a b c bc ac left right : OTerm alpha)
    (hbc : Nonempty (Derivation body Delta (graph2 denseMeasureMerge bc b c)))
    (hac : Nonempty (Derivation body Delta (graph2 denseMeasureMerge ac a c)))
    (hl : Nonempty (Derivation body Delta (graph2 denseMeasureMerge left a bc)))
    (hr : Nonempty (Derivation body Delta (graph2 denseMeasureMerge right b ac))) :
    Nonempty (Derivation body Delta (eqn left right)) := by
  apply queryCases queries ![a,b,c] _
  intro beta j ys Theta hj hq
  have hx : (fun i => (![a,b,c] i).relabel j) = ![a.relabel j,b.relabel j,c.relabel j] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i
  rw [hx] at hq
  obtain ⟨ha,hb,hc,hmbc,hmac,hml,hmr⟩ := recover
    (a.relabel j) (b.relabel j) (c.relabel j) ys hq
  rw [eqnRelabel]
  have hbcj := renameInto hbc j Theta hj
  have hacj := renameInto hac j Theta hj
  have hlj := renameInto hl j Theta hj
  have hrj := renameInto hr j Theta hj
  rw [graph2Rename] at hbcj hacj hlj hrj
  exact atComponents (a.relabel j) (b.relabel j) (c.relabel j)
    (ys 0) (ys 1) (ys 2) (ys 3) (ys 4) (ys 5)
    (bc.relabel j) (ac.relabel j) (left.relabel j) (right.relabel j)
    (ys 6) (ys 7) (ys 8) (ys 9) ha hb hc hbcj hacj hlj hrj hmbc hmac hml hmr

#print axioms exact_OpenDenseMeasureInterchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureInterchangeProofV1
