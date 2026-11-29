# Lane rules — local Fable continuation, 28 November 2026

Read this whole file before doing anything. The working directory for every command is the Lean
package root of the **2026-11-25 worktree**:

`/home/other/storage/projects/palace2/projects/inverse/logic-lineages-papers-formalization-2026-11-25/formalization`

(below: `ROOT`). This round's home is `verification/local-fable-continuation-2026-11-28/` (below: `HOME`).

## What the project is, and where it stands

Lean 4 (pinned `v4.32.0-rc1`, pinned Mathlib) formalization of papers 16–20. The comparison register is
**163 checked / 4 pending**. The four pending statements are Paper 16
(`16-persistent-marking-termination-ordering/`, two levels up from `ROOT`): `lem:arithmetic-accessibility`,
`thm:upper`, `thm:height`, `thm:main`.

**Everything now rests on `lem:arithmetic-accessibility`.** The ordinal side is finished: the tower
calibration, the endpoint identification with the independently defined source ordinal, and the actual ID₁
norm theorem are all checked, and `Paper16SourceBHAssemblyProofV1` derives upper/height/main from
`UniformAccessibility` as its sole input.

The accessibility lemma has to be a derivation inside the formalized ID₁ calculus. Its skeleton is compiled:
for an installed window `A` with stack programs `P`, constructor programs `Q`, rank bound `N` and beta-target
program `bt`, `OpenRows A L₀ U c P Q N bt → AllTerms A c`
(`Paper16AccessibilityMilestoneOpenRowsTargetsV2` / `…ProofV2`). A Codex-coordinated round of 28 November
(`verification/three-sol-continuation-2026-11-28/`, **read its `HANDOFF.md` in full**) supplied concrete
programs and **23 of the 30 `OpenRows` fields** on one finite addressed selection
(`…FiniteAddressedProofV2`, targets `…SelectedProgramsTargetsV10`). **Seven original fields remain, with
their statements unchanged:** `instApplication`, `instLambda`, `instHead`, `constructorStep`,
`variableTarget`, `variableInstanceStep`, `instanceStep`
(`verification/three-sol-continuation-2026-11-28/root/SELECTED-V10-FIELD-COMPARISON.json`). All seven must
hold on ONE installed tuple (one `A`, `P`, `Q`, `U`, `bt`), which is described but not yet built:
`verification/three-sol-continuation-2026-11-28/root/FINAL-WINDOW-INTEGRATION.md`.

A rule of that round you must keep: a numerical calibration (a statement that a program computes a given
function on numerals) is never an internal open-term law, and an internal conditional contract is never
counted as one of the seven fields. Only a derivation of the field as stated, on the common tuple, counts.

## Parties

- **root** — Claude Fable 5.2 in the user's Claude Code session: records, coordination, receipt checks.
- **Fable F** — structure and beta rows (`instApplication`, `instLambda`, `variableTarget`,
  `variableInstanceStep`, `instanceStep`) and the common final tuple.
- **Fable G** — constructor rows (`instHead`, `constructorStep`).

Each lane writes only its own new Lean modules and its own directory `HOME/<lane>/`.
**Nobody in this round runs Git or ssh**, and nobody edits `AGENTS.md`, `README.md`, `TARGETS.json`,
`CURRENT-COMPARISON-TARGETS.json`, the manuscripts, the toolchain/pins, `scripts/`, or anything under
`verification/` outside `HOME`. The worktree holds a very large amount of uncommitted work by earlier
rounds (several hundred modules written on 28 November): leave all of it exactly as it is.

## Hard rules

1. **Compiler.** The only way to run Lean is
   `bash verification/remote-thinkpad/tp.sh gate MODULE [MODULE...]`
   run from `ROOT`. It sends newer sources to a second machine, runs the repository's `scripts/check.py`
   there (4096 MiB heap and RSS caps, 2048 MiB free-memory floor, one Lean process at a time), and brings
   objects, receipts and logs back; it waits by itself when another lane is compiling. Never call `lean`, `lake`, or `check.py` directly; never run two gates at once from one lane.
   Lanes share one compiler; a gate on a cached closure takes 10–30 seconds, a cold closure of several
   thousand modules much longer. Read neighbouring proofs and
   get the draft right on paper before gating; batch several new modules into one gate call. A gate on a
   module compiles its uncached local imports first; cached modules print `CACHE_HIT`. Receipts land in
   `build-reports/<id>.json` with a log per module. If the gate reports a wait timeout, just run it again
   later; completed dependency rows are kept.
   Run long gates in the background and keep thinking/drafting meanwhile.
2. **Never edit an existing `.lean` file you did not create in this round.** Accepted modules are
   hash-pinned; changing one invalidates the cache of everything importing it. New work goes in new
   modules. If an existing statement is unusable, write a new module beside it and say why.
3. **Never delete anything.** No `rm`, no `mv` over an existing file, no `git clean`. A failed draft stays
   on disk: copy it to `HOME/drafts/<lane>/` with a one-line note before overwriting your own working
   module, or keep it under a new name. A hook will stop any deleting command and ask the user — treat
   that as a stop sign, do not rephrase the command to get past it.
4. **Freeze the target before the proof.** If the statement you are proving is not already an existing
   `def … : Prop` in a Targets module, first write a `…Targets.lean` module (definitions only) and a
   short `HOME/<lane>/<KEY>-SOURCE-MAP.md` saying which paper statement / TARGETS.md checkpoint it
   serves, what is assumed, and what is *not* claimed. Record its sha256 in your ledger. After that the
   Targets file does not change; if it must, keep the old one, use a new name, and say why.
   Prefer proving statements that already exist as frozen targets.
5. **Do not weaken a claim to fit a limit.** No `sorry`, no `axiom`, no `native_decide`, no extra
   hypotheses that assume the conclusion. Standard axioms only (`propext`, `Classical.choice`,
   `Quot.sound`); end each proof module with `#print axioms <theorem>` so the gate log shows them.
   If a route fails, say so plainly; a recorded stop with the exact reason is a valid result. If you find
   that a frozen target is false or mis-stated, write a short report in your lane directory and move to
   another target — do not repair someone else's target in place.
6. **Stay inside `ROOT`** (and read-only in the manuscript directory). No network, no installs, no
   dependency updates, no writes elsewhere. Scratch files go under `HOME/<lane>/`.
7. **Resources.** The gate caps RSS at 4096 MiB *including file-backed olean maps* (it was 1536 MiB until
   28 November; modules written under the old cap keep private imports for that reason). A stop after ~2 s CPU
   is import footprint, not proof search: make heavy suppliers private `import` (not `public import`) and
   keep Targets modules on the lightest public imports. A stop after many seconds with large anonymous
   RSS is elaboration: the usual cause is `omega`/`simp` over big terms — move arithmetic into a lemma
   over abstract naturals/ordinals and apply it.

## House style that compiles (saves hours)

- Files start with `module`, then imports, then `@[expose] public section` (Targets) or
  `public section` (proofs). Exported `rfl`/`decide` facts need `@[expose]`.
- Paper 16 object-calculus proofs: `Derivation body Γ φ` natural deduction; eigenvariables through
  continuation lemmas with `(β) (j : α → β) (Δ)`; suppliers such as `programCases`,
  `programCompositionCases`, `compositionRecover`, `zeroSuccessorCases`, `optionGraphCases`,
  `valueUnique`, `outputTransport`, `headTransport`, `natInduction`, `renameInto`; one
  `…Rename`/`…Subst` syntax lemma per formula family. Untyped `have`s using these fail to infer
  `body`/`Γ` — always give the type. `attribute [local irreducible] programGraph` keeps terms small.
- Copy the import list and `open` block from the nearest accepted neighbour rather than guessing
  names; grep for a lemma before assuming it exists (use `command grep`, plain `grep` here skips
  git-ignored files). Mathlib names for this pin differ from memory often enough
  (`add_le_add_right` argument order, `lt_or_le`, no `norm_num` in some closures) that checking the
  spelling in an accepted neighbour is faster than a failed gate.
- Modules under `LogicLineages/NativeModule/` are module-system copies of legacy files; a module-system
  file cannot import a legacy (non-`module`) root, so import the `NativeModule` twin when one exists.

## Ledger and hand-back

Keep `HOME/<lane>/LEDGER.md` current as you go (append-only): targets chosen or frozen (path + sha256),
gate receipts (id, modules, pass/fail), failed routes with the reason, and at the end a "state and next"
paragraph. Root reads the ledger and the files, not your memory. When a target passes its gate, write
`HOME/<lane>/<KEY>-EVIDENCE.json` with: module names, sha256 of each new source file, the passing receipt
id, and the `#print axioms` lines copied from the gate log.

Report honestly: what passed the gate, what is drafted but ungated, what failed and why. Your final
message to root should be short: theorems gated (names + receipt ids), drafts not gated, blockers, and
what you would do next.
