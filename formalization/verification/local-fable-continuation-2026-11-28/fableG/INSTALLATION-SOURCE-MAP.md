# INSTALLATION: the constructor rows' program equations are satisfiable in the prescribed order

Frozen target module `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorStepInstallationTargetsV1.lean`
sha256 `d4ac32e27b3e27716fd2d54e5e0107db473d9ed009dda2d360c29e8b4872fb9e` (first passing gate `1795905407075390228-3503936`).

**Serves.** `constructorStep`, through the hypothesis `ConstructorInstallation` of
`ConstructorStepOnInstalledRaw` (RAW-CASES). Source of the requirement:
`three-sol-continuation-2026-11-28/root/FINAL-WINDOW-INTEGRATION.md`, "Raw constructor front and one path":
choose `Q.rank`/`base`/`extras` before the raw guard; the guard reads no path-dependent `Q.below`; define
`Q.below` from the final `A.path` afterwards.

**Why it matters.** `ConstructorInstallation` contains `A.raw = fiveRootRaw A C W₀ Q oldRaw` and
`Q.below = compareConstructors (dCore A.scalar A.path permutation) Q …`. `A.path` is built from `A.raw`, and
`fiveRootRaw` takes the whole record `Q`. Read naively the two equations are circular. They are not:

* `FiveRootRawIgnoresBelow`: `fiveRootRaw A C W₀ (withBelow Q b) oldRaw = fiveRootRaw A C W₀ Q oldRaw` for every
  `b` — an identity of program terms (Mark, Lower, Copy, Stat checks unfold; the Select check by induction over
  the route list and the argument list).
* `SelectedConstructorsInstallation`: with the constructor programs of the checked 23-field selection
  (`selectedOrderedConstructors A slotGuard (statPairFuel C (fixed S K) K) extrasFuel`), an installed window whose
  raw program is `fiveRootRaw A C slotGuard (selectedConstructors A slotGuard (constantZero 2)) oldRaw` — a term
  that mentions no path — has all six equations, for any stack with the two stack equations.
* `SelectedStackEquations`, `AdmittedStackEquations`: `validatedStack` (V10) and `admittedStack` both have them.

**Assumed.** Nothing beyond the displayed premises. **Not claimed.** Existence of an installed window with
that raw program (its all-input calibration is checked numerically in the Sol round —
`…StatRestrictedRawProofV1`, `…SelectRawCalibrationProofV1`, `…InstalledCopyProofV1` — but the window itself is
the common tuple's obligation); any `OpenRows` field. Note the base fuel: the Stat consumer fixes
`baseFuel = statPairFuel C (fixed S K) K`; V10 leaves `baseFuel` free, so the tuple must choose this one.
