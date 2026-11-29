module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawContextFrameBasics
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationGuardProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open NumberedWindowRawContextAlgorithm (tick context)
open NumberedWindowRawContextFrameBasics (showNode nextLiteral)
open NumberedWindowRawContextFrameView (view)
open NumberedWindowRawContextFocusProof (typeEq headEq termEqCode argsEqCode natEq)
open NumberedWindowRawWitnessBits (rawBit)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowPreservationGuardProof (annotated ordinaryParts appParts lamBody toExtras)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceFocusProofV1 (admittedFocus)

theorem exact_AdmittedWitnessTrace : AdmittedWitnessTrace := by
  intro S K root s hs
  cases hs with
  | terminal flag => exact .terminal flag
  | live flag w C q r source accepted =>
    cases w with
    | root w =>
      simp only [tick,encodeWitness,showNode]
      exact .terminal _
    | lam w =>
      cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case lam σ q =>
        cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
        case lam ρ r =>
          simp only [rawBit,Bool.and_eq_true] at accepted
          have move := AdmittedWitnessState.live false w (C.push σ) q r (lamBody source) accepted.2
          simpa only [tick,encodeWitness,showNode,nextLiteral,view,context,typeEq,
            accepted.1,if_true] using move
    | ordinaryBase i w =>
      cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case ordinary f qs =>
        cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
        case ordinary g rs =>
          simp only [rawBit,Bool.and_eq_true] at accepted
          obtain ⟨base,_,guard⟩ := ordinaryParts source
          obtain ⟨q,r,admitted,child,found⟩ := admittedFocus w i qs rs (toExtras base) guard accepted.2
          have move := AdmittedWitnessState.live false w C q r admitted child
          simpa only [tick,encodeWitness,showNode,nextLiteral,view,context,headEq,
            accepted.1,if_true,found,Option.map_some] using move
    | numberedBase i w =>
      cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case numbered f τ k qs es =>
        cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
        case numbered g ρ l rs et =>
          simp only [rawBit,Bool.and_eq_true] at accepted
          obtain ⟨base,_,_,guard,_⟩ := NumberedWindowNumberedDomainProof.parts source
          obtain ⟨q,r,admitted,child,found⟩ := admittedFocus w i qs rs (toExtras base) guard accepted.2
          have move := AdmittedWitnessState.live false w C q r admitted child
          obtain ⟨⟨⟨⟨head,result⟩,level⟩,extras⟩,_⟩ := accepted
          have sameLevel : (k == l) = true := (natEq k l).trans level
          simpa only [tick,encodeWitness,showNode,nextLiteral,view,context,headEq,typeEq,argsEqCode,
            head,result,sameLevel,extras,Bool.and_self,if_true,found,Option.map_some] using move
    | numberedExtra i w =>
      cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case numbered f τ k bs qs =>
        cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
        case numbered g ρ l bt rs =>
          simp only [rawBit,Bool.and_eq_true] at accepted
          obtain ⟨_,extras,_,_,guard⟩ := NumberedWindowNumberedDomainProof.parts source
          obtain ⟨q,r,admitted,child,found⟩ := admittedFocus w i qs rs extras guard accepted.2
          have move := AdmittedWitnessState.live false w C q r admitted child
          obtain ⟨⟨⟨⟨head,result⟩,level⟩,base⟩,_⟩ := accepted
          have sameLevel : (k == l) = true := (natEq k l).trans level
          simpa only [tick,encodeWitness,showNode,nextLiteral,view,context,headEq,typeEq,argsEqCode,
            head,result,sameLevel,base,Bool.and_self,if_true,found,Option.map_some] using move
    | auxFunction w =>
      cases q <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
      case auxApp σ τ q a =>
        cases r <;> try (simp only [rawBit,Bool.false_eq_true] at accepted)
        case auxApp ρ υ r b =>
          simp only [rawBit,Bool.and_eq_true] at accepted
          have move := AdmittedWitnessState.live false w C q r (annotated (appParts source).1) accepted.2
          obtain ⟨⟨⟨dom,cod⟩,arg⟩,_⟩ := accepted
          simpa only [tick,encodeWitness,showNode,nextLiteral,view,context,typeEq,termEqCode,
            dom,cod,arg,Bool.and_self,if_true] using move

#print axioms exact_AdmittedWitnessTrace
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawTraceProofV1
