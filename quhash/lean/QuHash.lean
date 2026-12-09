import QuHash.Paper
import QuHash.QueuePasses
import QuHash.Average
import QuHash.Commitment

/-! # QuHash proofs

Run `lake build` from the repository's `lean/` directory.

* `QuHash.Paper.quHash_main` combines computational binding with the
  public wire operations' size, resource, correctness, and continuation
  guarantees (`thm:main`).
* `QuHash.Bridge.length_le_live_add_active` is the active-deletions
  observation. `QuHash.queue_length` proves `lem:space`.
* `QuHash.Passes.sharp_cleanup_threshold` proves both branches of
  `thm:budget`. The coefficient is specified by an exact rational
  comparison with the smaller radical root.
  `QuHash.Bridge.queue_length_of_floor_schedule` and
  `QuHash.Bridge.scheduledBudget_mod` cover the rational-budget footnote.
* `QuHash.Passes.queue_passes` proves `lem:queue-passes`, with legal
  concrete histories that approach each ideal iterate from below.
* `QuHash.Average.average_load_process` and
  `QuHash.Average.average_load_process_all_honest` prove
  `thm:average-load` for finite conditional samples of concrete FIFO
  histories. The inequalities clear denominators of the expectations.
  `QuHash.Average.average_load_process_mixture` covers an outer law
  over finitely many contingent policies.

`QuHash.Security.binding_collision_qpt` and
`QuHash.Security.checkpoint_collision_qpt` certify the runtime of the
two reductions. They retain the public setup key from the source game.
The quantum execution backend supplies the native stage and its outcome
law. Lean checks the classical suffix and composition.
`QuHash.Paper.negligible_iff_positive_polynomial` connects the
inverse-power security games to the paper's negligibility definition.

`QuHash.Commitment.collision_to_openings` proves the fixed-coins
reduction from a digest collision to a violation of public two-opening
binding. Resource counts assume the FIFO and dictionary operation model
used in the paper.
-/
