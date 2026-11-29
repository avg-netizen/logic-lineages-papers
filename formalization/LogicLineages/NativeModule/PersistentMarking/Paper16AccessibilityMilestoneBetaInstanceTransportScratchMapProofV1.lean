module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenScratchMapNil : OpenScratchMapNil := by
  intro F B α Γ arg depth
  exact nilValue (constantZero 2) (scratchMapStep F) z ![arg,depth]
    (zeroConstantValue ![arg,depth])

theorem exact_OpenScratchMapCons : OpenScratchMapCons := by
  intro F B α Γ input arg depth head tail mappedHead mappedTail result oldCell mapped rest newCell
  let xs : Fin 4 → OTerm α := ![head,mappedTail,arg,depth]
  have mapHead : D B Γ (programGraph (scratchMapHead F) mappedHead xs) := by
    apply compositionValue F ![.projection 2,.projection 3,.projection 0]
      mappedHead xs ![arg,depth,head] mapped
    intro i
    exact Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs)
      (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j))) i
  have current : D B Γ (programGraph (scratchMapStep F) result xs) := by
    apply compositionValue consCode ![scratchMapHead F,.projection 1]
      result xs ![mappedHead,mappedTail] newCell
    intro i
    exact Fin.cases mapHead (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i
  exact consValue (constantZero 2) (scratchMapStep F) input head tail mappedTail result ![arg,depth]
    oldCell rest current

#print axioms exact_OpenScratchMapNil
#print axioms exact_OpenScratchMapCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1
