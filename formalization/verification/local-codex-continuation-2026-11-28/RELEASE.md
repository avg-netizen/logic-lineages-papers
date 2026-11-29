# Papers continuation, 28 November 2026

The owner requested continuation from the latest logic-lineages papers work, use of the existing
ThinkPad compilation method, and a 4 GiB compiler memory cap where helpful. This releases public
formalization from historical pauses. No private research or provider lane is restarted.

Worktree: `logic-lineages-papers-formalization-2026-11-25`, branch
`formalization/paper16-continuation-2026-11-25`, fetched head `dca7fbc8c` plus preserved owner work.
The latest source is the head window, including `exact_HeadLiteralWindowOpenRows`, checked in receipt
`1795851917851129043-2335490` but omitted from the previous lane ledger. The earlier shape-window
summary is superseded by this window. Bound-variable steps and lambda-step classification are proved
on it; the program construction and remaining open rows are still required.

Use `verification/remote-thinkpad/tp.sh gate MODULE…`, one gate at a time. Both active wrappers now
set heap/RSS caps to 4096 MiB. Keep the 2048 MiB free-memory floor, one thread, existing time limits,
machine-wide locks and the ThinkPad's 6 GiB enclosing scope. Its mirrored checker receives these
arguments directly. Preserve frozen mathematics, manuscript text and existing drafts.

The cache previously required identical memory caps. The checker now accepts evidence produced
under smaller heap/RSS caps, while requiring all other profile settings and all original source,
object, compiler, receipt and log identities. Cache-hit rows explicitly retain `verified_profile`.
Stricter caps require recompilation; original evidence is not relabelled.

Register starts at 161 checked / 6 pending. This release claims no numbered promotion. Work remains
local unless separately published.
