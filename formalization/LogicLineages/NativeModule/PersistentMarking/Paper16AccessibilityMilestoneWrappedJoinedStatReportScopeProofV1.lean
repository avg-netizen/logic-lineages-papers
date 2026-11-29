module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof

/-! Frozen 28d75999. Projection recovery rules expose each report at its
original physical tape after a single original finite output block. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph1 graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryRecover unaryRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalParserSupportProof (programsCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1

attribute [local irreducible] programGraph

private theorem one {α : Type} (x : OTerm α) :
    (Fin.cons x Fin.elim0 : Fin 1 → OTerm α) = ![x] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem two {α : Type} (x y : OTerm α) :
    (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → OTerm α) = ![x,y] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem exact_OpenStatUnaryReports : OpenStatUnaryReports := by
  intro n p B α Γ v goal use
  let ps : Fin n → Program n := fun i => .composition p (fun _ : Fin 1 => .projection i)
  apply programsCases ps v goal
  intro β j Δ out keep items
  apply use β j Δ out keep
  intro k
  let xs : Fin n → OTerm β := fun i => (v i).relabel j
  have got := unaryRecover p (.projection k) (out k) (xs k) xs (items k) (projectionValue k xs)
  simpa only [unary,graph1,xs,one] using got

theorem exact_OpenStatContextReports : OpenStatContextReports := by
  intro n p B α Γ ctx v goal use
  let xs : Fin (n+1) → OTerm α := Fin.cons ctx v
  let ps : Fin n → Program (n+1) := fun i => .composition p ![.projection i.succ,.projection 0]
  apply programsCases ps xs goal
  intro β j Δ out keep items
  apply use β j Δ out keep
  intro k
  let ys : Fin (n+1) → OTerm β := fun i => (xs i).relabel j
  have got := binaryRecover p (.projection k.succ) (.projection 0) (out k)
    (ys k.succ) (ys 0) ys (items k) (projectionValue k.succ ys) (projectionValue 0 ys)
  simpa only [graph2,two,ys,xs,Fin.cons_succ,Fin.cons_zero] using got

#print axioms exact_OpenStatUnaryReports
#print axioms exact_OpenStatContextReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
