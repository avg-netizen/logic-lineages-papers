from pathlib import Path
import hashlib
import sys

srcdir = Path('LogicLineages/NativeModule/PersistentMarking')
verify = Path('verification/three-sol-continuation-2026-11-28/sol_structure')
prefix = 'Paper16AccessibilityMilestoneRawDepthChild'
phase = sys.argv[1]
assert phase in {'targets', 'proofs'}

def replace(text, old, new):
    assert old in text, old
    return text.replace(old, new)

numeric = 'Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalNumericProofV1'
lexical = 'Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2'
open_proof = 'Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1'
outputs = []
for layer in ('Selection', 'OpenRows'):
    suffix = 'Targets' if phase == 'targets' else 'Proof'
    origin = srcdir / f'{prefix}BoundSyntaxFront{layer}{suffix}V1.lean'
    dest = srcdir / f'{prefix}LambdaLexicalFront{layer}{suffix}V2.lean'
    source = origin.read_text()
    for step in ('Selection', 'OpenRows'):
        for kind in ('Targets', 'Proof'):
            source = source.replace(f'BoundSyntaxFront{step}{kind}V1', f'LambdaLexicalFront{step}{kind}V2')
    source = source.replace('BoundSyntaxFront', 'LambdaLexicalFront')
    source = source.replace('finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))))',
                            'lexicalResultBase s base₀ Tg')
    for tv in ('tv','A.typeGuard'):
        guard = f'(selectedBiAuxType s T {tv})'
        prior = f'finiteResultBase s (variableFrontWindow {guard} (boundFrontWindow {guard} (lambdaClipWindow (atomTypeFront base₀))))'
        source = source.replace(prior, f'lexicalResultBase s base₀ {guard}')
    if phase == 'targets':
        source = source.replace('public import ', f'public import LogicLineages.NativeModule.PersistentMarking.{lexical}\npublic import ', 1)
        where = 'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)'
        source = replace(source, where, f'{where}\nopen {lexical} (lexicalResultBase)')
        if layer == 'OpenRows':
            source = replace(source, '/-- The finite-result window with a calibrated dispatch leaf front and the original structural and open rows. -/\n', '')
            source = replace(source, 'def LambdaLexicalFrontLiteralWindowOpenRows : Prop :=',
              '''open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (ActualPrecedingLambdaChild)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)

def LambdaEarlierOnInstalledWindow (s : Settings) (seed : Program 2)
    (T V TV M : Program 1) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx bind body result : OTerm α) (goal : Formula α),
    let Q := joinedAuxiliaryWindow s (lexicalResultBase s seed T) T V TV M
    Nonempty (Derivation B Γ (windowAt Q ctx result (lambdaTerm bind body))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cod : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      ActualPrecedingLambdaChild s seed T B Δ (ctx.relabel j) (bind.relabel j)
        (body.relabel j) (result.relabel j) cod →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def LambdaLexicalFrontLiteralWindowOpenRows : Prop :=''')
            source = replace(source, 'Preserves (recursiveTypedMemo Base) boundObserver ∧',
                              'Preserves (recursiveTypedMemo Base) boundObserver ∧\n      LambdaEarlierOnInstalledWindow s base₀ Tg V A.typeGuard baseM ∧')
    else:
        dependency = numeric if layer == 'Selection' else open_proof
        source = source.replace('public import ', f'import LogicLineages.NativeModule.PersistentMarking.{dependency}\npublic import ', 1)
        where = 'open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)'
        source = replace(source, where, f'{where}\nopen {lexical} (lexicalResultBase)')
        if layer == 'Selection':
            begin = source.index('  have clippedFit :=')
            end = source.index('  let Va :=', begin)
            source = source[:begin] + f'''  have baseFit := {numeric}.exact_LexicalResultBaseFit s base₀ Tg
    grammar support baseFit₀ typeFit₀
''' + source[end:]
        else:
            source = source.replace('  let clipped :=', '  let lexical := NumberedWindowInternalCoverLambdaLexicalWindowTargets.lambdaLexicalBase s base₀ Tg\n  let clipped :=')
            source = source.replace('(atomTypeFront base₀)', '(atomTypeFront lexical)')
            source = source.replace('(typeFront 3 1 base₀)', '(typeFront 3 1 lexical)')
            source = source.replace('(exact_OpenTypeFront 3 1 base₀)', '(exact_OpenTypeFront 3 1 lexical)')
            source = replace(source, '    guards, windowFit, leastFit, rawCalibration, exact_SelectedMemoPreservesBound s X base Tg V A.typeGuard baseM, headered,',
              f'''    guards, windowFit, leastFit, rawCalibration, exact_SelectedMemoPreservesBound s X base Tg V A.typeGuard baseM,
    {open_proof}.exact_LexicalResultLambdaChild s base₀ Tg V A.typeGuard baseM, headered,''')
        source = source.replace(hashlib.sha256((srcdir / f'{prefix}BoundSyntaxFront{layer}TargetsV1.lean').read_bytes()).hexdigest(),
                                hashlib.sha256((srcdir / f'{prefix}LambdaLexicalFront{layer}TargetsV2.lean').read_bytes()).hexdigest())
    dest.write_text(source)
    outputs.append(dest)
if phase == 'targets':
    outputs += [srcdir / f'{lexical}.lean',
                srcdir / f'{prefix}BoundSyntaxFrontOpenRowsTargetsV1.lean',
                Path('../16-persistent-marking-termination-ordering/sections/ordinals.tex')]
(verify / f'FINITE-LAMBDA-LEXICAL-FRONT-V2-{phase.upper()}-PINS.sha256').write_text(
    ''.join(f'{hashlib.sha256(file.read_bytes()).hexdigest()}  {file}\n' for file in outputs))
