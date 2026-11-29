# Open bound seed and frame evidence

Local receipt `1795858750885686016-164` passed
`Paper16AccessibilityMilestoneStructuralStackBoundSeedProofV1`. Target
SHA-256 `deddafdefdae9e1ad733243511389f694a5acca7519e8d4896a64c518bd149d8`,
proof SHA-256 `dd913b0dad8571f7396ad1507dba668bad0a3edc0d1cc5cebf6c46d034ff9f91`.
Log `../root/local-independent-2-bound-seed.log`.

Local receipt `1795858764397603322-178` passed
`Paper16AccessibilityMilestoneStructuralStackCursorProofV1`. Target
SHA-256 `4aa0027d0c7dcee682d3aa68b4b8940fe8364c80e4ad1a9f5e2acf368fe96f9d`,
proof SHA-256 `8df597242bb5e3256d44e7be51ff5f5ee5944b8af8ddae0c4ccd78c1c74f8bc8`.
Log `../root/local-independent-2-stack-cursor.log`.

Local receipt `1795858777863839209-192` passed
`Paper16AccessibilityMilestoneStructuralStackFrameProofV2`. Target
SHA-256 `a23ac336fe56916dc0b8d90d2954526fa463b6d921aa27f43841452cd1191156`,
proof SHA-256 `2e06cd5f93d2bd1ccb720c3bab12d37886335eeabf10d53b98b4e86a00fa2641`.
Log `../root/local-independent-2-stack-frame.log`.
That batch stopped later at the first instance proof.

The exact declarations expose the same seed on popped and pushed
bound inputs and the typed/lexical structure of an actual frame push.
All audited axioms in these passed declarations are standard.

## Addressed frame extensions

- Local receipt `1795859144971888354-171`, `exact_FrameInstanceBoundary`, `exact_FrameInstancePositive` and `exact_FrameInstanceReports`. Proof pin `a6cf412e70f33944960b45064508eecd5b4f36bd62dccc774a86fc8ea79fafd1`. Gate log `../root/local-independent-3-stack-frame.log`.
- Local receipt `1795859504344306146-90`, `exact_FramedNewestBound` and `exact_FramedOlderBoundCore`. Proof pin `838bef390a2586e5a01c57cc8853e985aa29aa943338e0f8c97d2f5ee3ea4ace`. Gate log `../root/local-independent-4-frame-bound.log`.
- Local receipt `1795859519925585677-104`, exact numeric lexical leaf preservation and `exact_OpenBoundFrontWindow`. Proof pins `6af112dbb67506de030303cef95773229731eaae5673583e8ffd91b366872d4f` and `7d236b5574217f9ba68b4cadf1d9b7ff262ce7aeb26489dce04a65fc42267b96`. Gate log `../root/local-independent-4-lexical-front.log`.
- ThinkPad receipt `1795859986644623420-2445253`, `exact_ParsedContextTail` and `exact_ParsedContextPush`. Gate log `../root/remote-independent-5-context-parser.log`.
- ThinkPad receipt `1795861868852691681-2467805`, `exact_JoinedBoundSlot`. Target pin `3c9f066f6294c47ec17bf867140ebe24db09e21e2c0b04712b8a8d65bf48789c`, proof pin `d5403de67bae8cb8110ed860d0135a29b8c328ad8f2b7e5873f56f2c854a9eba`. Gate log `../root/remote-independent-6-bound-slot.log`.

These checkpoint audits use only `propext`, `Classical.choice`, and `Quot.sound`.

## Lexical slot, observer, and typed carrier

- ThinkPad receipt `1795862671339789213-2476904`, exact original lexical slot and drop reports. Proof pin `392a4f1e25ca2219409073e3aacbba3649356e939a2ac786e158d20af4f2bb14`. Gate log `../root/remote-independent-7-bound-lexical.log`.
- Local receipts `1795862671128405230-173`, `1795862746673036813-187`, and `1795862780359773338-201`, bound observer, same-type raw edge isolation, and preservation through the typed memo. Gate logs `../root/local-independent-6-bound-observer.log`, `../root/local-independent-6-bound-exchange.log`, and `../root/local-independent-6-bound-memo.log`.
- Local receipt `1795862876444913068-239`, lexical-front preservation of the stored-type and no-ground-lambda rows. Gate log `../root/local-independent-6-leaf-preserve.log`.
- Local receipt `1795863024161091254-33`, `exact_BoundCarrierInContext`. Proof pin `69dd61cdcdbc1fb69c71ee728b1f84fe713b735b88aa2de67b50f477b67355f7`. Gate log `../root/local-independent-7-bound-carrier.log`.
- ThinkPad receipt `1795862839750715683-2480261`, `exact_FrameCoordinates` and `exact_FrameGuardForBound`. Proof pin `cc4b179130632b148fca8e82a4561931b5cb86d11b4a9cf70b311335905a5649`. Gate log `../root/remote-independent-7-frame-coordinates.log`.
- ThinkPad receipt `1795863048479740783-2484509`, `exact_ScalarCoordinateReports` and `exact_BoundCoordinateCases`. Proof pin `663397c36e3470c7d329b3955968dc6dd5688f872973fe86837fa31bf3f17ecd`. Gate log `../root/remote-independent-8-bound-coordinates.log`.

The completed audits in these receipts use only `propext`, `Classical.choice`, and `Quot.sound`.
- ThinkPad receipt `1795863262167299937-2487580`, `exact_EmptyCursorRepeat`, `exact_CursorSeedEmpty`, and `exact_FramedEmptyOlder`. Repaired cursor proof pin `6e7a467681c645a39c0b08a83007e799e2fa2558cd9e000be50b7c5f9a77316f` and frame proof pin `9b07359311ac0c237d603e4b1bfb18f65783d84cc14f7f51ce5ff1426abc2e91`. Gate log `../root/remote-independent-8-cursor-empty.log`.
- Local receipt `1795863161420539391-85`, `exact_BoundWindowInContext`, actual child Q and coverage from its parser, type, slot, and raw syntax. Proof pin `572f3a5aae50bd57a4d2b5f2e2f92fbb41b62166f13313215917a87c7ec0b482`. Gate log `../root/local-independent-7-bound-window.log`.

## Selected lexical window and shared substitution matrix

- Local receipt `1795863355599420968-73` checked the bound syntax selection and open rows on one installed window. Proof pins `7a562f6cccc26f5d2c86d412a69a8815a317cd422bbb375d087db83df7cab271` and `1dc820e55668144a5840b933d0102b5751cf98b38cfd8c56eb79d4be9d06beb9`.
- ThinkPad receipts `1795863962548855069-2498367` and `1795863996290785315-2498838` checked selected context parsing and the actual same-window bound child. Proof pins `57d0f295e3e176adf9cd44509cb23703c7282de7c9b462347495177f178ab481` and `d45d9fe0d2d14bbd052675c14bb431b99647e9ff7d31dbb7bd2ff00d2aa56ff4`.
- ThinkPad receipts `1795864384073226470-2504280` and `1795865034709236618-2512258` checked all literal bound-index and free-variable lambda replay in the actual final joined window. Proof pins `02e43c6554efafde7350936e4fb0277646f9fd917467f3c46bacb5da8ced6cb4` and `f6156ed9a1f05e6def1a737b972b03878f63a1d33c979ec3505aa1fb2431d8cf`.
- ThinkPad receipt `1795864344609923322-2503777` checked the exact zero-depth matrix slot compatibility with the original bound cursor. Proof pin `9311e0129fdf92e76913024946879f8218de715c97f6424676361cfcc6b2eb72`.
- ThinkPad receipt `1795865065331694838-2512753` checked the numeric cursor iteration on every encoded stack list and all counts, including the residual offset when the list is exhausted. Proof pin `22951c71630949af30ec9bb734da78aed7f8e2f8bf9ebf8bd8038f4b26c22b7f`. Gate log `../root/remote-independent-13-matrix-cursor.log`.
- ThinkPad receipt `1795865244089031835-2515953` checked `exact_ValidatedPushCanonical` for both the empty stack and a physical previous frame. Proof pin `00c7ceedfe0400f1a9787e42a99d318e6e43734d4742c8c87d7e8427d30c4c20`. The later full pushed-bound module in the same receipt required repair. Gate log `../root/remote-independent-14-push-bound.log`.
- ThinkPad receipt `1795865719882392293-2522956` checked `exact_MatrixSlotCursor`, `exact_MatrixSlotLocal`, `exact_MatrixSlotExhausted`, and `exact_MatrixSlotHit`. The open recurrence uses the exact physical subtraction graph and the original cursor. The branch proofs keep a local index, rebuild the exhausted index, or shift the addressed term returned by the cursor. Proof pin `d3f6971fbc98112ff1b0a80aa956dbe5af721edc044b65518cb9878c7af0387e`. Gate log `../root/remote-independent-15-matrix-slot-open.log`.

Each completed theorem audit in these receipts uses at most `propext`, `Classical.choice`, and `Quot.sound`.

- Local receipt `1795866930286911600-17` checked `exact_ValidatedPushBound` at proof pin `f260c847bf0b0c5de9335b87d8dc35d35724053aac53df0d0b84a0653abe3ef8` against the unchanged target `9bb4d6c9b6e0885738f12a44ef6018235e82409c8946715c31605924d9193f29`. The checked continuation returns equality to the latest pushed argument at the matching type, or an actual typed predecessor bound carrier and its old-instance report. Gate log `../root/local-independent-22-push-bound.log`.
- ThinkPad receipt `1795865881567876986-2525057` checked `exact_TypedContextGuardPush` with proof pin `fdc03da0366cff1797bf5279cc6b48913245a3ec7a445ae9bcd8ae357b5a737c`. The numerical context calibration checked under `1795865005671634232-2511705`.
- ThinkPad receipt `1795865933928744487-2525955` checked the two actual matrix/frame graph correspondences at proof pin `12c8b4f62de8db2201ece776c7cf4c744afc48210322251c1801edf40a6da629`. Gate log `../root/remote-independent-16-matrix-frame.log`.
- ThinkPad receipts `1795866530722116906-2533885` and `1795866554509952259-2534345` checked physical typed-frame entry reports, base/cons introduction, parser case elimination, and the equivalence between the checked-frame guard and its exact source fold. Gate logs `../root/remote-independent-18-typed-frame.log` and `../root/remote-independent-18-typed-frame-read.log`.
- ThinkPad receipt `1795866622228880744-2535708` checked `exact_MatrixApplicationRowIntro` and `exact_MatrixApplicationCases` at proof pin `5fa8cbe056b25bd2e954c2d383cd6fc3a8263f182ff5ab06d33fda06fc872785`. The actual tag-6 output preserves both types and exposes the two transformed child calls at the same depth.
- ThinkPad receipt `1795866646502613829-2536201` checked `exact_StackMatrixBoundFitAtPositiveDepth` at proof pin `62284eb04dafe4512d033332e5ecef838be036d4a73d9b92d3393800f6179786`. The exact fit is against the original simultaneous `boundRaw` computation, with physical address entries at positive depth.

## Admitted frames and actual least transport

- ThinkPad receipts `1795867886171477413-2555940` and `1795867910271171928-2556584` checked the native typed-frame step and its exact cons elimination. Gate logs `../root/remote-independent-20-typed-frame-step.log` and `../root/remote-independent-20-typed-frame-fold.log`.
- ThinkPad receipt `1795868626648920646-2569561` checked `exact_DecodedMatrixSubstitution`, proof pin `95ffc42ba9382e14a5ce46e274917c0feb38248fdd32b2ed02f775d821197759`. It ties the literal bounded matrix to the original simultaneous term and list substitution at every binder depth for an exact encoded bound callback. Gate log `../root/remote-independent-22-decoded-matrix.log`.
- ThinkPad receipts `1795868660096591595-2570262` and `1795868685740898594-2572158` checked the admitted stack boundary, typed checked-frame condition, and exact empty/nonempty split. Proof pins `acb2d636a436c64fb64467251a6b0e6c660dd79f18b7630eb9d41251ac211ae2` and `f51efd6ee899260694e6d4446f82bdd0bb724139da04adb430439d054819afc2`.
- ThinkPad receipt `1795868764457698212-2573725` checked the original typed-context reinstallation, using the actual replacement callback, positive address check, and hop tape. Proof pin `3420b25dbc10dd94f6ff6714e313ef6f256cb045c158e5b955e7721a427f6843`.
- ThinkPad receipt `1795868797279287596-2574702` checked `exact_FilteredAuxiliaryLeastCases`, with proof pin `abc290df8fa7361cea35583f3dd1eeaa04afe52a2d2fb4f05e79f953de3a49a1`. The selected tag-six shape retains both types. Each actual child comparison transports the exact reported least, in both directions.
- ThinkPad receipts `1795868970818632561-2578585` and `1795869001933240854-2579506` checked the full encoded stack bound callback and the original simultaneous syntax fit of the actual frame seed and bound cursor. Proof pins `e74cc80b00a7edaf17df0c7ba236b2b2c9a2faf71b787abd7e5913b0d9eb005c` and `5edf88937f1cda3f63139a3f088c96c2ed8483acda835392fc54bc6f1d67ec89`.
- ThinkPad receipt `1795869056439668382-2580296` compiled and audited `exact_CheckedFrameNil`, `exact_CheckedFramePush`, and `exact_CheckedFramePop` at proof pin `fd60da4c91586d8670a0be8be1346d6c2a2cf1b9b8e19c3cc094bf6ee798e0e9`. The later admitted push-bound assembly in this batch reached the worker CPU limit.
- ThinkPad receipt `1795869248429784929-2583702` checked `exact_OpenObservationEdgeClosure` and `exact_FrameImageObservationRead`, proof pin `af269b7e656d4e684ccdc7b1d04ac71926932e1ed22e87f0bededb4d39b85a3c`. The edge proof uses the universally quantified original observation formula. The read equivalence retains the original matrix result and literal least application.
- ThinkPad receipt `1795869726082172196-2593582` checked `exact_PackedLeastObservationTransfer` and `exact_PackedCommonLeastObservation`, proof pin `8914c77a4a50c3d2449bb1c5ca3ddceb04a9ab2cc6fce56dccf1d4225898fc8b`. The derivation crosses the real original finite rounds and the chosen minimum member. The latter theorem gives identical observations on the two input representatives when both share that actual packed least.

- ThinkPad receipt `1795870351955895926-2608602` checked the exact admitted older-frame core at proof pin `c5d1d5cf9b6bbb1b8472b801f99f55a687a3916253d0b1ec1f61cbc2d99a6084`. It directly retapes the original prior bound instance to the admitted frame with the newest entry removed. The later concrete proof assembly hit the worker CPU limit.
- ThinkPad receipts `1795870511116322561-2611176` and `1795870534800797527-2611772` checked the exact application identity branch and the actual nonempty typed frame's two recursive child images and original destination parent least. Proof pins `217506e542d04be6c4be59f2ca118276d22be62f899a77f29399c8063c376336` and `8d59661b4fcaab59301fab2bb9f2b9b3162749772798e22654636256ff057b69`.
- ThinkPad receipts `1795870920990869659-2623556`, `1795870986033003919-2625740` and `1795871012607633596-2626137` checked the physical shape of arbitrary finite scalar addresses, scalar reconstruction at a typed raw image's actual minimum, and the exact original parser and type fold under an accepted context. Proof pins `78ca6ff12dc75080ac5ca336196e3009f00837fb763b40bd62eacbf0f644b440`, `48c7b71a28dc030e2db490ccb58cc857c970918b3730b094a544314a0d3a5f48` and `019f7f9fbb910948caf81f3dc45b7f6d3ca26312f2578fb9d4f5a6cd5d771fc9`.
- ThinkPad receipts `1795871075615786359-2627845` and `1795871110092490954-2628404` checked literal identity of accepted elementary atom/bound exchange edges and free-variable reconstruction at an arbitrary formed destination context. The proof pins are `bbd42cfb1ab59be290077102003b6353186d59dbe28d5887ff6e684af1fdb334` and `a66fd19cc643c6d41c041907fe067157e78eb5ecdc21b302842e8306d1273da4`.
- ThinkPad receipts `1795871245897143547-2631690` and `1795871734223472009-2638985` checked the abstract proof of admitted push-bound transfer and the explicit program equalities interface. The concrete proof passed separately below.
- The root joined the original validated stack's full pushed-bound rule into the actual finite `A` on ThinkPad receipt `1795871691454856271-2638109`. The verified reached count is 23 of 30 internal open rows on one tuple. The public statement register is 162 of 167. The admitted same-matrix successor remains in progress and belongs to a distinct source packet.

## Same-program substitution and context replay

- ThinkPad receipt `1795872020761912694-2645847` checked `exact_AdmittedPushBound`. Proof pin `da9bec3b6e43d073be1e7a29340a0fce4ee953dfd0d1db05d57b27f884b9512d`. Gate log `../root/remote-independent-27-admitted-push-r2.log`.
- ThinkPad receipt `1795872142800310886-2649224` checked `exact_FilteredAuxiliaryOperands`. Proof pin `816b4250fb216cd04c721583db67f617735f9783c25d200dfef39e37c9716efd`. Gate log `../root/remote-independent-27-auxiliary-operands.log`.
- ThinkPad receipt `1795872170378295756-2649865` checked `exact_CoveredMemoWindowReports and exact_JoinedAuxiliaryChildren`. Proof pin `174e55c415245212875dc2485cf12e3e3a289ef749cae318ee3dd302668e9510`. Gate log `../root/remote-independent-27-auxiliary-windows.log`.
- ThinkPad receipt `1795872240631888759-2651730` checked `exact_AuxiliaryMatrixTypingStep`. Proof pin `7043ac1bbe0f690a8dc916d2c1acf0413f650094643183adcae1ad3d64d996c3`. Gate log `../root/remote-independent-27-auxiliary-typing.log`.
- ThinkPad receipt `1795872972279789500-2664887` checked `exact_CheckedFrameNilSource and exact_ParsedFrameListCases`. Proof pin `9cc29d04a827ff71838810b16faa4a08cd0bca5b5ba9616975d36b2e7d162c8d`. Gate log `../root/remote-independent-28-frame-list-r2.log`.
- ThinkPad receipt `1795873119852112191-2669486` checked `exact_ParsedConsScratch`. Proof pin `b4bbfc6fd56e37abae5337524ac3118b6de5dfc035d95ff6930114df8ccc865a`. Gate log `../root/remote-independent-28-parsed-cons.log`.
- ThinkPad receipt `1795873144899760002-2670702` checked `exact_SeedCoverageRecontextualizes`. Proof pin `fec80d0b818477e9e974ad698dc1f403d26858b964c1363fa2d96b050b203b29`. Gate log `../root/remote-independent-28-coverage-replay.log`.
- ThinkPad receipt `1795873769889141796-2682125` checked exact_CheckedFrameHeadCases and exact_TypedFrameEntryScalar. Proof pin `123cab96e77c12ae6b8d11ec0427eb2c52e78deedf1fa99e050578825fc84f0f`. Gate log `../root/remote-independent-29-typed-frame-head.log`.
- ThinkPad receipt `1795873795817065933-2682836` checked exact_TypedFrameStepEntryCell and exact_TypedFrameFoldEntryCell. Proof pin `6bd55e4fa9372ca4f61ab25564cc8a430b2976910502e9f38c417cd92c8ce613`. Gate log `../root/remote-independent-29-frame-entry-cell-r2.log`.
- ThinkPad receipt `1795873873690347247-2685147` checked exact_OpenBottomFrontWindow and exact_OpenBottomSyntax. Proof pin `eab54cb3877601ddf62253b4101e6f962aa4f2e0113c4efdf705acc9b779d195`. Gate log `../root/remote-independent-29-bottom-front-open-v2.log`.
- ThinkPad receipt `1795874030363841863-2688984` checked exact_CursorRepeatAcrossPush, exact_MatrixPushCursorAgreement, and exact_MatrixPushCursorNewest. Proof pin `100a26ece4bd71e6563c54c81eefee0f559e9033c9493ca179887b950aba86e6`. Gate log `../root/remote-independent-29-matrix-push-cursor.log`.
- ThinkPad receipt `1795874781684669342-2704435` checked exact_GoodPackedCellCases and exact_CheckedFramePackedHeadCases. Proof pin `3854bf4c21af446255001e5a422ac44ea95991252f4d6dde1ee9a2eed2569328`. Gate log `../root/remote-independent-30-frame-packed-head-r2.log`.
- ThinkPad receipt `1795874811194749021-2705111` checked exact_BottomFrontWindowCalibrated and exact_BottomSyntaxCalibrated. Proof pin `50eb03a9810232df222440143a187c79abc4cabd78b083e9c594b20675cb6cac`. Gate log `../root/remote-independent-30-bottom-fit-v2-r2.log`.
- ThinkPad receipt `1795874834394192011-2705657` checked exact_FormedBottomRecontextualizes. Proof pin `bebe8e40188f892297c3c66c0a5ac07ecae75b1dad27b3ff059a931ce7d8d842`. Gate log `../root/remote-independent-30-formed-bottom-v2-r2.log`.
- ThinkPad receipt `1795874864353848657-2706252` checked exact_BoundWindowSlotAtParser and exact_BoundWindowWeakening. Proof pin `6e859fb8e4ab5af8ca0b177182cc981e1044583bbe6a3ba203070d2fa396eae0`. Gate log `../root/remote-independent-30-bound-weakening-r2.log`.

## Symbolic cursor and context-independent formation

- ThinkPad receipt `1795876499053335115-2747898` checked the repaired cursor suffix induction as a dependency. It uses the original repeat program at an arbitrary symbolic count. Receipt `1795877100316079478-2766589` then checked the actual suffix selection and the zero-depth older-hit branch. Its outer proof stopped later in older-run composition.
- ThinkPad receipts `1795875714723127377-2727071` and `1795877565474070776-2784246` checked the actual newest cases and the global object bound policy. The selected bound policy uses pin `b3c72a8541478111b65d845792782be8f48dc3e6fb054da921137c40ab31b3ee`. It gives the original matrix fusion formula at arbitrary depth and index on one admitted old frame. The corresponding original U and stack share the same shift wrapper.
- ThinkPad receipts `1795875770035709804-2728400` and `1795875862880087455-2731216` checked the elementary typed auxiliary image edge and actual live finite address syntax extraction. Pins `00b7f11cd11dd9922ab8625bf1672fd6c96a588d8c3d91787289a7987b68706a` and `e407b8662ae9004cd083b60e5aeb363c181b3657f4fea5413c259d1d900683dd`.
- ThinkPad receipts `1795875800393957654-2729641`, `1795875824779013739-2730175`, and `1795877179932941219-2769221` checked the original nullary numeric front, physical empty head calls, and same-window ordinary and numbered nullary replay. The replay proof pin is `3eed7196efee61e517a6cb671ff4b3e5ea33cc7f6b21d6bed0f05c246dd91084`.
- ThinkPad receipt `1795877397662750139-2777122` checked the actual predecessor and earlier-column lookup. Receipt `1795877531753275987-2782335` checked the genuine constructor-routing predecessor and row builder before a later annotation error. Receipt `1795878331752774217-2809666` checked the inverse row reader and six original syntax and admission formation and inversion statements. Admission proof pin `8331cf74be2636c4c8d70c6954d966fbade3d79c44aa88f4569e221e262dd3fe`.
- ThinkPad receipts `1795876981259423886-2762284`, `1795877911628685751-2795470`, and `1795878112599251205-2801972` checked original annotation callbacks, the five actual symbolic annotation rules, and all-input annotation calibration. The numeric proof pin is `24f239f33187cd034b2cb6cd32e22171bca849b55db2c821b49ec5d6d49b619c`. The same exact annotation programs are used by the beta lane's checked recursive lexical requirement program.
- None of these independently checked successor suppliers are counted in the accepted 23-row tuple.
- ThinkPad receipt `1795878998127073151-2880053` checked the all-input object agreement between the original outer cursor and the depth-zero raw matrix. It also checked the actual admitted stack instance opener on every address report. Proof pins `f009b7e204431958b4c8a1d96f8c75c52fc6f280f2970bb531c76338f6e698a3` and `a8c968848ecd2a79fdf83e2ec2cdcc78c953eb9ed1261331785ab42779475d12`.
- The independent tower cofinality theorem passed its exact source alias on ThinkPad receipt `1795879205352453755-2894299` and was adopted by the root. The public register is now 163 of 167. The accepted accessibility assembly remains at 23 of 30 exact internal rows.

## Actual typed matrix scope and observed application images

- ThinkPad receipt `1795880624201339288-3001389` checked the admitted binder diagonal against the installed singleton and frame matrix, proof pin `ccb4dc12514db41707a92076fa2d354a89a1e15109ea9ea808544db07e9c98dd`.
- ThinkPad receipt `1795881141395338676-3021483` checked the transparent structural syntax, original finite admission and lexical seed calibration. Receipt `1795881611637666997-3032901` checked the original structural syntax to selected unit syntax introduction.
- ThinkPad receipts `1795881395157264491-3028203` and `1795881509471836112-3030825` checked actual matching prefix context cases and both physical dropped context fields on an admitted frame.
- ThinkPad receipt `1795883166375102917-3074259` checked `exact_ImageWindowFromSelected` and `exact_ImageAuxiliaryWindows` using the actual filtered least and the same joined window endpoints.
- ThinkPad receipt `1795883198178448865-3075279` checked `exact_CoherentNonAuxWindowIntro` from the physical old/lexical/syntax/coverage reports. Receipt `1795883379902155137-3080450` checked `exact_CoherentWindowErasure` by open strong induction at all raw codes.
- ThinkPad receipt `1795883565457087385-3085315` checked `exact_JoinedWindowMinimum` and `exact_ImageApplicationCanonicalIntro` at proof pin `bf066d6b88d466cfafd83a43bfec5ee45f712a497bc3260fb62c05d1539203e8`. The successful application uses the exact parent minimum and its two actual child minima.
- ThinkPad receipt `1795884412673602218-3107762` checked the local and exposed bound policy and the typed entry image for the coherent selected window. The policy proof pin is `1b7dc9e1ae7500205a831f333f383efe33061db30bf9851f655309b4929cd0e6`, and the typed live entry proof pin is `03b4b3514a436e0c8636cd062dde82d399e3f075cb05e9651ba520e13712fa9c`. The general typed matrix check at `1795883598396265965-3086270` discharges the generic matrix input to the checked installed weakening adaptor.
