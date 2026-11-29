from pathlib import Path
import hashlib
import sys

native = Path('LogicLineages/NativeModule/PersistentMarking')
out = Path('verification/three-sol-continuation-2026-11-28/sol_structure')
prefix = 'Paper16AccessibilityMilestoneStructuralStack'
phase = sys.argv[1]
suffix = {'targets':'Targets', 'proofs':'Proof'}[phase]
parts = ['LambdaBoundChild', 'LambdaBoundReplay', 'SelectedContext', 'LambdaFreeReplay', 'PushBound']
new = []
for part in parts:
    prior = native / f'{prefix}{part}{suffix}V1.lean'
    dest = native / f'{prefix}{part}{suffix}V2.lean'
    text = prior.read_text()
    for dep in parts:
        for kind in ('Targets','Proof'):
            text = text.replace(f'{prefix}{dep}{kind}V1', f'{prefix}{dep}{kind}V2')
    text = text.replace('open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontSyntax)',
                        'open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)')
    for entries in ('variableFrontWindow variableFrontSyntax', 'variableFrontSyntax variableFrontWindow'):
        text = text.replace(f'open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 ({entries})',
          'open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)\n'
          'open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)')
    if phase == 'targets':
        if part == 'SelectedContext':
            text = text.replace(f'public import LogicLineages.NativeModule.PersistentMarking.{prefix}LambdaBoundChildTargetsV2',
               f'public import LogicLineages.NativeModule.PersistentMarking.{prefix}ContextParserTargetsV1\n'
               'public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof')
        else:
            text = text.replace('public import ',
               'public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2\npublic import ', 1)
    else:
        old_target = native / f'{prefix}{part}TargetsV1.lean'
        target = native / f'{prefix}{part}TargetsV2.lean'
        text = text.replace(hashlib.sha256(old_target.read_bytes()).hexdigest(),
                            hashlib.sha256(target.read_bytes()).hexdigest())
    dest.write_text(text)
    new.append(dest)
(out / f'STACK-SYNTAX-IMPORT-V2-{phase.upper()}-PINS.sha256').write_text(
   ''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}\n' for p in new))
