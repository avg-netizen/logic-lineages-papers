# Physical empty argument observation

Frozen `Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1.lean` SHA-256 `d90870ffc09e5941c7bb080c4d79ee18beab599613d629ab999adb001201c377`.

The unchanged matrix stores a literal zero in its base scratch row. The original arg projector `cellTail` evaluates to zero on this code. At a positive key for the empty input, the existing nil branch constructs a genuine selected pair row whose tail is zero. `MatrixEarlierArgumentValue` transfers the actual tail projection across the physical earlier lookup, with no assumption that the complete earlier row is a nonzero packed pair. This closes the depth-zero empty-list base needed by the general argument recursion.
