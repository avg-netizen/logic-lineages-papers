module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFallbackFrameProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickOpenScratchProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! The genuine first contextual lambda tick, with zero terminal flag and
exact original child scratch. Frozen targetdc2a3df3f38f7202fb7823f5bb58f613257a3cd96c45538c7084e1aedb4bf31d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorContextTickProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawFunctionFrame (witnessShape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick
open NumberedWindowInternalSparseRawTickTargets (stateTerm)
open NumberedWindowInternalSparseRawTickOpenScratchProof (liveRead)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (emitGraph)
open Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV1
open Paper16AccessibilityMilestoneCommonTupleConstructorFallbackFrameProofV1 (exact_OpenConstructorFallbackFrame)

attribute [local irreducible] programGraph

theorem exact_OpenConstructorContextTick : OpenConstructorContextTick := by
  intro tag head arity slot kept kind P B α Γ flag q r position a child b w source fields pair
  let F := constructorFallback
  have tagRange : tag = 2 ∨ tag = 3 ∨ tag = 4 := by
    simp only [Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1.ConstructorFrameKind,Prod.mk.injEq] at kind
    rcases kind with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp
  let frame := frameValueTerm a child b
  let initial := stateTerm flag (frameValueTerm q w r)
  let final := stateTerm z frame
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have noFast : D B Γ (programGraph tagFiveTest z xs) :=
    onTape witnessShape 1 z xs (exact_OpenLiteralOtherTag 5 tag 1 [position,child] (by omega))
  have noRoot : D B Γ (programGraph rootTest z xs) :=
    onTape (nodeGood (literal 1 0) 1) 1 z xs (exact_OpenLiteralOtherTag 0 tag 1 [position,child] (by omega))
  have emitted : D B Γ (programGraph (emitState (constantZero 3) F) final xs) :=
    emitGraph (constantZero 3) F z frame xs (constantZeroValue xs)
      (exact_OpenConstructorFallbackFrame tag head arity slot kept kind B α Γ q r position a child b source fields pair)
  have contextual : D B Γ (programGraph
      (branch rootTest (emitState (constantZero 3) F) (emitState (rootCall P) (constantZero 3))) final xs) :=
    zeroBranchIntro rootTest (emitState (constantZero 3) F) (emitState (rootCall P) (constantZero 3))
      final xs noRoot emitted
  have live : D B Γ (programGraph (liveTick P F) final xs) :=
    zeroBranchIntro tagFiveTest
      (branch rootTest (emitState (constantZero 3) F) (emitState (rootCall P) (constantZero 3)))
      (emitState (constantZero 3) NumberedWindowInternalSparseRawFunctionFrame.chosenFrame)
      final xs noFast contextual
  obtain ⟨found,hq,hw,hr⟩ := liveRead (body := B) (Γ := Γ) flag q w r
  have perform : D B Γ (programGraph (performLive P F) final ![initial]) := by
    apply compositionValue (liveTick P F) ![rowSource,rowWitness,rowDestination] final ![initial] xs live
    intro i
    exact Fin.cases hq (Fin.cases hw (Fin.cases hr (fun i => Fin.elim0 i))) i
  exact successorBranchIntro stateFrame (.projection 0) (performLive P F) final
    (packedBody [q,w,r]) ![initial] found perform

#print axioms exact_OpenConstructorContextTick
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorContextTickProofV1
