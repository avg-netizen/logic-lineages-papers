from pathlib import Path
import hashlib
import re
import sys

root = Path('LogicLineages/NativeModule/PersistentMarking')
out = Path('verification/three-sol-continuation-2026-11-28/sol_structure')
prefix = 'Paper16AccessibilityMilestoneRawDepthChild'
phase = sys.argv[1]
assert phase in {'targets', 'proofs'}
artifacts = []

def edit(source, old, new):
    assert old in source, old
    return source.replace(old, new)

for layer in ('Selection', 'OpenRows'):
    suffix = 'Targets' if phase == 'targets' else 'Proof'
    start = root / f'{prefix}BoundFront{layer}{suffix}V1.lean'
    end = root / f'{prefix}BoundSyntaxFront{layer}{suffix}V1.lean'
    source = edit(start.read_text(), 'BoundFront', 'BoundSyntaxFront')
    # The lexical slot machinery remains the same program.
    source = source.replace('exact_BoundSyntaxFrontWindowCalibrated', 'exact_BoundFrontWindowCalibrated')
    source = source.replace('exact_BoundSyntaxFrontKeeps', 'exact_BoundFrontKeeps')
    source = source.replace('(selectedValidity V₀)', '(selectedValidity (boundSyntax tv V₀))')
    source = source.replace('A.typeGuard (selectedValidity (boundSyntax tv V₀))',
                            'A.typeGuard (selectedValidity (boundSyntax A.typeGuard V₀))')
    if phase == 'targets':
        source = edit(source, 'open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)',
                      'open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)\n'
                      'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)')
        source = source.replace('(ActualLeastCalibration)', '(ActualLeastCalibration ActualRawCalibration)')
        if ' (ActualLeastCalibration ActualRawCalibration)' not in source:
            source = re.sub(r'^(open NumberedWindowInternalSparsePathAdvanceTargets)(.*)$',
                            lambda m: m[1] + m[2].replace('ActualLeastCalibration', 'ActualLeastCalibration ActualRawCalibration'),
                            source, flags=re.M)
        is_raw_fit = source.count('ActualRawCalibration')
        assert is_raw_fit > 0
        source = edit(source, 'ActualLeastCalibration s A.least ∧',
                      'ActualLeastCalibration s A.least ∧\n      ActualRawCalibration S.entries s A.raw ∧')
        if layer == 'Selection':
            old = 'ActualLeastCalibration s L ∧'
            source = source.replace(old, old+'\n      ActualRawCalibration xs s (guardedRaw raw) ∧', 1)
            sep = source.index('def BoundSyntaxFrontJoinedRules')
            source = source[:sep] + edit(source[sep:], old, old + '\n      ActualRawCalibration xs s raw ∧')
        source = edit(source, 'public import ',
                      'public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1\npublic import ') if source.count('public import ') == 1 else source.replace(
                          'public import ', 'public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1\npublic import ', 1)
    else:
        source = source.replace('public import ', 'import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1\npublic import ', 1)
        source = edit(source, 'open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)',
                      'open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)\n'
                      'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)')
        source = edit(source, 'windowFit, leastFit,', 'windowFit, leastFit, rawCalibration,')
        source = source.replace('windowFit,leastFit,', 'windowFit,leastFit,rawCalibration,')
        if layer == 'Selection':
            source = edit(source, 'open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)',
                          'open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw exact_LiteralAtomicGuardedRaw)')
            source = edit(source, 'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)',
                          'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)\n'
                          'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1 (exact_BoundSyntaxCalibrated)')
            source = edit(source, '(exact_CoverSelectedValidityCalibration V₀ vFit₀)',
                          '(exact_CoverSelectedValidityCalibration (boundSyntax tv V₀)\n      (exact_BoundSyntaxCalibrated tv V₀ calls.2.1 vFit₀))')
            source = edit(source, 'guards,windowFit,hL,?_⟩',
                          'guards,windowFit,hL,exact_LiteralAtomicGuardedRaw xs s raw rawFit,?_⟩')
        else:
            source = edit(source, 'exact_OpenShapeFrontSyntax A.typeGuard V₀',
                          'exact_OpenShapeFrontSyntax A.typeGuard (boundSyntax A.typeGuard V₀)')
            source = edit(source, 'T (selectedValidity (boundSyntax tv V₀)) baseM₀',
                          'T (selectedValidity (boundSyntax A.typeGuard V₀)) baseM₀')
        old_target = root / f'{prefix}BoundFront{layer}TargetsV1.lean'
        new_target = root / f'{prefix}BoundSyntaxFront{layer}TargetsV1.lean'
        source = source.replace(hashlib.sha256(old_target.read_bytes()).hexdigest(),
                                hashlib.sha256(new_target.read_bytes()).hexdigest())
    end.write_text(source)
    artifacts.append(end)

def sha(p):
    return f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}\n'

if phase == 'targets':
    artifacts += [root / f'{prefix}BoundFront{l}TargetsV1.lean' for l in ('Selection', 'OpenRows')]
    artifacts += [root / 'Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1.lean',
                  Path('../16-persistent-marking-termination-ordering/sections/ordinals.tex')]
(out / f'FINITE-BOUND-SYNTAX-FRONT-{phase.upper()}-PINS.sha256').write_text(''.join(map(sha, artifacts)))
