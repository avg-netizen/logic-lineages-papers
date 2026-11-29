module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericThinChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTickProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorThree)
open NumberedWindowFieldAlgorithm (pack unpackNode)
open NumberedWindowRawContextAlgorithm (tick RawRoot)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (run field cursor)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (headTailOfCell cellAt)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (predEvaluation)
open NumberedWindowInternalSparseRawTick
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparseRawFunctionFrame (tagFiveNext encodeFrame)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape)
open NumberedWindowInternalSparseRawFunctionFrameNumericThinChecks (exact_AllRawFunctionFrame)
open NumberedWindowInternalSparseRawTickNumericASTProof
  (rootOne rootZero tagFiveOne tagFiveZero liveValue actualRootValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
  (constructorFocusWitness typedFallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1

private theorem originalFallback (root : RawRoot) (flag : Bool) (q w r : Nat)
    (noRoot : ¬ ∃ a, unpackNode w = some (0,[a])) :
    tick root (flag,some (q,w,r)) = (false,fallbackValue q w r) := by
  cases seen : unpackNode w with
  | none => simp [tick,fallbackValue,seen]
  | some data =>
    rcases data with ⟨_ | tag,fs⟩
    · rcases fs with _ | ⟨p,_ | ⟨x,xs⟩⟩
      · simp [tick,fallbackValue,seen]
      · exact False.elim (noRoot ⟨p,seen⟩)
      · simp [tick,fallbackValue,seen]
    · simp [tick,fallbackValue,seen]

private theorem typedLive (Ann : Program 1) (root : RawRoot) (p other : Program 3)
    (hp : ActualRoot root p) (ho : TypedFallbackCalibration Ann other)
    (flag : Bool) (q w r : Nat) :
    evaluate (liveTick p other) (tape q w r) =
      encodeState (typedTick Ann root (flag,some (q,w,r))) := by
  rw [liveValue]
  by_cases five : ∃ child, unpackNode w = some (5,[child])
  · obtain ⟨child,seen⟩ := five
    have yes := (tagFiveOne q w r).mpr ⟨child,seen⟩
    rw [yes,if_neg (by decide : (1 : Nat) ≠ 0),exact_AllRawFunctionFrame]
    simp [typedTick,constructorFocusWitness,tick,tagFiveNext,encodeState,seen]
  · rw [tagFiveZero q w r five,if_pos rfl]
    by_cases base : ∃ a, unpackNode w = some (0,[a])
    · obtain ⟨payload,seen⟩ := base
      have yes := (rootOne q w r).mpr ⟨payload,seen⟩
      rw [yes,if_neg (by decide : (1 : Nat) ≠ 0),actualRootValue root p hp q w r payload seen]
      simp [typedTick,constructorFocusWitness,tick,encodeState,encodeFrame,seen]
    · rw [rootZero q w r base,if_pos rfl,ho]
      change pack [0,encodeFrame (typedFallbackValue Ann q w r)] =
        encodeState (if constructorFocusWitness w then
          ((tick root (flag,some (q,w,r))).1,
            (tick root (flag,some (q,w,r))).2.filter (Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1.sameFrameType Ann))
          else tick root (flag,some (q,w,r)))
      rw [originalFallback root flag q w r base]
      unfold typedFallbackValue
      cases constructorFocusWitness w <;> rfl

private theorem frameRead (flag frame : Nat) : run stateFrame (pack [flag,frame]) = frame := by
  have tail : run cellTail (pack [flag,frame]) = pack [frame] :=
    (headTailOfCell (cellAt flag (pack [frame]))).2
  have head : run cellHead (pack [frame]) = frame :=
    (headTailOfCell (cellAt frame (pack []))).1
  simp only [stateFrame,field,cursor,applyValue,tail,head]

private theorem bodyRead (flag q w r : Nat) :
    run rowBody (pack [flag,pack [q,w,r]+1]) = pack [q,w,r] := by
  rw [rowBody,applyValue,frameRead] <;> exact predEvaluation (pack [q,w,r]+1)

private theorem rowRead (flag q w r : Nat) :
    let n := pack [flag,pack [q,w,r]+1]
    run rowSource n = q ∧ run rowWitness n = w ∧ run rowDestination n = r := by
  have q0 : run cellHead (pack [q,w,r]) = q ∧ run cellTail (pack [q,w,r]) = pack [w,r] :=
    headTailOfCell (cellAt q (pack [w,r]))
  have w0 : run cellHead (pack [w,r]) = w ∧ run cellTail (pack [w,r]) = pack [r] :=
    headTailOfCell (cellAt w (pack [r]))
  have r0 : run cellHead (pack [r]) = r := (headTailOfCell (cellAt r (pack []))).1
  have rest := bodyRead flag q w r
  exact ⟨by simp only [rowSource,applyValue,rest,q0.1],
    by simp only [rowWitness,applyValue,rest,q0.2,w0.1],
    by simp only [rowDestination,applyValue,rest,q0.2,w0.2,r0]⟩

private theorem activeValue (p other : Program 3) (flag q w r : Nat) :
    evaluate (performLive p other) (pack [flag,pack [q,w,r]+1] ::ᵥ nil) =
      evaluate (liveTick p other) (q ::ᵥ w ::ᵥ r ::ᵥ nil) := by
  let n := pack [flag,pack [q,w,r]+1]
  change evaluate (liveTick p other) (List.Vector.ofFn (fun i : Fin 3 =>
    evaluate ((![rowSource,rowWitness,rowDestination] : Fin 3 → Program 1) i) (n ::ᵥ nil))) = _
  rw [vectorThree]
  change evaluate (liveTick p other)
    (run rowSource n ::ᵥ run rowWitness n ::ᵥ run rowDestination n ::ᵥ nil) = _
  obtain ⟨hq,hw,hr⟩ := rowRead flag q w r
  rw [hq,hw,hr]

theorem exact_EncodedTypedRawTick : EncodedTypedRawTick := by
  intro Ann root p other hp ho s
  rcases s with ⟨flag,_ | ⟨q,w,r⟩⟩
  · rw [chosenTick,evalBranch]
    change (if run stateFrame (pack [flag.toNat,0]) = 0 then pack [flag.toNat,0] else _) =
      pack [flag.toNat,0]
    rw [frameRead,if_pos rfl]
  · rw [chosenTick,evalBranch]
    change (if run stateFrame (pack [flag.toNat,pack [q,w,r]+1]) = 0 then _ else
      evaluate (performLive p other) (pack [flag.toNat,pack [q,w,r]+1] ::ᵥ nil)) = _
    rw [frameRead,if_neg (Nat.succ_ne_zero _),activeValue]
    exact typedLive Ann root p other hp ho flag q w r

#print axioms exact_EncodedTypedRawTick
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTickProofV1
