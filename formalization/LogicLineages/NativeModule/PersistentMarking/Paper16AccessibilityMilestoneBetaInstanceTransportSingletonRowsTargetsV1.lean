module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (packNode)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1

structure MatrixNumericRows (bound : Program 3) (input depth : Nat) : Prop where
  free : ∀ ty name, matrixTermValue bound input depth (packNode 0 [ty,name]) = packNode 0 [ty,name]
  boundField : ∀ ty index, matrixTermValue bound input depth (packNode 1 [ty,index]) =
    (evaluate bound (input ::ᵥ depth ::ᵥ packNode 1 [ty,index] ::ᵥ nil)).pred
  lambda : ∀ ty body, matrixTermValue bound input depth (packNode 2 [ty,body]) =
    packNode 2 [ty,matrixTermValue bound input (depth+1) body]
  bottom : ∀ ty, matrixTermValue bound input depth (packNode 3 [ty]) = packNode 3 [ty]
  ordinary : ∀ head args, matrixTermValue bound input depth (packNode 4 [head,args]) =
    packNode 4 [head,matrixArgsValue bound input depth args]
  numbered : ∀ head ty key left right, matrixTermValue bound input depth (packNode 5 [head,ty,key,left,right]) =
    packNode 5 [head,ty,key,matrixArgsValue bound input depth left,matrixArgsValue bound input depth right]
  auxiliary : ∀ dom cod fn arg, matrixTermValue bound input depth (packNode 6 [dom,cod,fn,arg]) =
    packNode 6 [dom,cod,matrixTermValue bound input depth fn,matrixTermValue bound input depth arg]
  argsNil : matrixArgsValue bound input depth 0 = 0
  argsCons : ∀ head tail, matrixArgsValue bound input depth (pair head tail + 1) =
    pair (matrixTermValue bound input depth head) (matrixArgsValue bound input depth tail) + 1

def ExactMatrixNumericRows : Prop :=
  ∀ (bound : Program 3) (input depth : Nat), MatrixNumericRows bound input depth

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1
