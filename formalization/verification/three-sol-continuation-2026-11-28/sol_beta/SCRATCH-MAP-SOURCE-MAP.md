# Original scratch list mapping

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1.lean` SHA-256 `cc00b715b6f1cd528ffc341c2ddbd684d1137c379fd655594945b0a8d1f75f7c` fixes the actual original ordered scratch list map as a Program 3 using `InternalRawListRecursion.listRec`. The constructor is the original `InternalListCodec.consCode` used by the literal bag permutation program.

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1.lean` SHA-256 `8818a6758dc233b79051e22406b5123d9216fe8442055ad2206cd24e993d6626` fixes the inverse observations under the same passive argument and depth. The source recursor is `InternalRawListRecursionProof.consForward` followed by `stepCases`. These produce the actual head callback, recursive tail map, and rebuilt code of the supplied map witness.

For a noninjective callback the mapped original residual may differ in order from a deterministic erase run on the mapped list. The intended transported erase conclusion is an actual permutation between the mapped input and a cons of the mapped deleted entry onto the mapped residual. Original cons introduction, adjacent exchange, and observer transitivity retain every multiplicity even for overlapping images.

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1.lean` SHA-256 `c67be7d09f8379eb02bbab2551f4cf0409c67088b9df6a28d54e02584eae351b` fixes the adjacent original cons swap used in the retained-head branch of mapped erasure. It is the literal cons-shift certificate with the first append operand consisting of the untouched adjacent entry, and actual append reports on both sides.

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1.lean` SHA-256 `b5114b170e35aa77be4158d6ab0a3d5ad89e8213e449a1680eb0a04aadd8cd80` freezes the physical successful erase decomposition. It reuses the actual `state` query and same paired found flag/residual from `NumberedWindowInternalLiteralScratchEraseBranchResidualProof` (SHA-256 `8f8bac5b7700e62668bbe1adc95de222e997f4ccdb9f52df45e87265175e31a8`). The zero and successful-tail branches follow `NumberedWindowInternalLiteralScratchEraseActualCountEffectProof` (SHA-256 `55c6f9a7bfda3f0a623d3a3510d2c7b965374f3d22d640c31ecf4b088b152538`) with exactly its one actual earlier call and preserved cons head.

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1.lean` SHA-256 `062bf568c420b97bd6a62d7e5542e95c4d9280e716d72a86399e3dfae82c2861` fixes mapped erasure as an exact original permutation graph, with every callback, actual state, retained code, and mapped report in the quantified original formula. It uses the deletion performed by the original arithmetic `state` Program2. The target assumes neither injectivity nor any object-level class equality.

`Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildTargetsV1.lean` SHA-256 `93493d2e3e5e1232fe009cb46bfa18244f3597947da6ad641c5e235d41618d33` fixes the exact kept-head reconstruction in the mapped erase induction. The comparison for the smaller tail is applied to the actual erased state and literal rebuilt cons, lifted under the same actual mapped head by original cons congruence, then adjacent-swapped and composed by original permutation transitivity.

## Original permutation preservation

The original members/erasures use `NumberedWindowInternalLiteralScratchEraseSuccessCasesProof`, `…EraseFoundProof`, and `…EraseReinsertProof`. The scoped member theorem retains the same original state and coordinates used to prove the comparator. Original literal count observer transitivity and cons cancellation carry induction through mapped left and right residuals. The positive map never requires distinct images.

- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberTargetsV1.lean` SHA-256 `9f3b7f526af98a77f8432ff48283e09e1931e977da90ed0dbdf86cff4105c4cc`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1.lean` SHA-256 `308b3e033f582e51f9ae99aa4a8f5bc761df68b62e508ea98d737ad8e1fbf8b7`

## Sparse input and original scratch parser

The exact cases below use `NumberedWindowInternalSparseFieldExistentialProof.someConsCases`, `NumberedWindowInternalSparseFieldParserThinMalformedProof.rejectMalformed`, and `NumberedWindowInternalOriginalRawConsParserReverseProof.exact_OriginalRawConsParserReverse`. At the existing successful original parse they keep the actual physical sparse cell, predecessor, literal scratch cons, and strict raw descent.

- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV1.lean` SHA-256 `ed8c9e5dbcb6bccbd3496088f3d2df59bf8306332b940b691939b442b4c0faac`

The bridge uses `singletonMatrixValue`, `matrixArgumentValue`, `exact_MatrixTermReportCases`, and `exact_MatrixProjectedCons` at their exact shared matrix stages, followed by `actualRawConsParser` for the original scratch cons. Each source sparse tail is smaller at the same original arithmetic input. Both directions use graph functionality on the identical result code.

- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV1.lean` SHA-256 `97fad620eec9d42f606e86cfed6ac1fa714f585a25f85ee671b5ecaa00e8c03c`

The raw bag bridge combines both exact positive parses of the original argument lists, the actual argument columns of the same physical matrix and the witnessed original scratch permutation. It returns positive original parses of their transformed raw lists and actual original permutation on these exact parser outputs.

- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV1.lean` SHA-256 `153a171522c916295ecd8a45942b71133afa2ac58fa6cacc83d4e8522e1b9537`

## Direct import correction

The first native sparse-parser target receipt 1795873218461440022-2673798 reported missing direct imports for original order and native scratch cons. V2 changes those imports and the downstream dependency names, preserving all target statements.

- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2.lean` SHA-256 `5fe1fbe6d91e3ec09ed1cb9781527c50c8f65002a9fb51e0c1e593e05a3c4731`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2.lean` SHA-256 `d356eab1a8bdac15cc53665e30eab0ff0d67a1d15b4181933b6e46999f3925ac`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV2.lean` SHA-256 `6e6f296ac59d19f070a0cda1342469709e4285fcadb832a90423a6e8dea2594c`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2.lean` SHA-256 `86fc90ad1d2e2c5039e267d78dfdd583ad5e4cb8197e5e01d838b993fd54e60a`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserScopeProofV2.lean` SHA-256 `d5a5f31653a247afb9ca6043c4c9a22be39e5a3e415e1439a7f7ca8be57e1ec6`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2.lean` SHA-256 `6dcd24f0f92d679204dc1de529d1edc9e8556b94a0f1c53d3362026e9ae4b6a0`
- `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagProofV2.lean` SHA-256 `20f4050efab59758d35d677efedf90f4ae67dc674915956930e720de4cdcf3ac`
