module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCode
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowSyntax

/-! The common physical matrix computes decoded simultaneous substitution
once its literal bound callback is calibrated to the chosen list. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowSyntax (NTerm NArgs substitute substituteArgs)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1 (matrixArgsValue)

def MatrixEncodedBoundFit (bound : Program 3) (input : Nat) (values : NArgs) : Prop :=
  ∀ (depth : Nat) (ty : Ty) (index : Nat),
    evaluate bound (input ::ᵥ depth ::ᵥ encodeTerm (.bound ty index) ::ᵥ nil) =
      encodeTerm (substitute values depth (.bound ty index)) + 1

def DecodedMatrixSubstitution : Prop :=
  ∀ (bound : Program 3) (input : Nat) (values : NArgs), MatrixEncodedBoundFit bound input values →
    (∀ (q : NTerm) (depth : Nat),
      evaluate (singletonMatrixValue bound) (input ::ᵥ depth ::ᵥ encodeTerm q ::ᵥ nil) =
        encodeTerm (substitute values depth q) + 1) ∧
    (∀ (qs : NArgs) (depth : Nat),
      matrixArgsValue bound input depth (encodeArgs qs) = encodeArgs (substituteArgs values depth qs))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV2

