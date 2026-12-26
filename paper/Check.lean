import Toromi.LifetimeLatticeBound
import APulso
import RestoreShear

/-! A client of the public library in the order of the article.
Each check prints the statement including its hypotheses. -/

-- 1. The question at a clock and the unforced inputs
#check Toromi.SuccessorProcedure.State
#check Toromi.Lifetime.observable
#check Toromi.Lifetime.observable_pos_iff_global
#check Toromi.Lifetime.weights_vanish_at_breakdown
#check Toromi.Lifetime.observable_restart
#check Toromi.Lifetime.observable_lipschitz
#check Toromi.Lifetime.observable_residual
#check Toromi.Lifetime.LatticeBound.lattice_sum
#check Toromi.GlobalControl.wiener_interpolation
#check Toromi.GlobalControl.wiener_mixed
#check Toromi.GlobalControl.self_integrated
#check Toromi.Lifetime.stopped_discount
#check Toromi.Lifetime.trajectory_stopped
#check APulso.coast_h3
#check APulso.observable_eq_one_iff
#check APulso.small_nonincreasing
#check APulso.small_dissipation
#check APulso.quadratic_tail
#check APulso.HeatLine.coast
#check APulso.HeatLine.reading

-- 2. The accumulated price, the advance budget and tests at a join
#check APulso.History
#check APulso.kick_bound
#check APulso.History.balance
#check APulso.History.bound_by_variation
#check APulso.History.variation_le_cost
#check APulso.History.switchOff
#check APulso.History.extend_of_budget
#check APulso.schedule_of_budget
#check APulso.Example.restore
#check APulso.StableTest
#check APulso.coastValue
#check APulso.ForcedOn.coast_of_residual
#check APulso.StableTest.coast_residual
#check APulso.StableTest.coast
#check APulso.StableTest.kick
#check APulso.payoff_lipschitz
#check APulso.payoff_residual

-- 3. Estimate an attained prefix, continue it, then edit it
#check APulso.Arc
#check APulso.ForcedOn.increment
#check APulso.ForcedOn.switchOff
#check APulso.Arc.reserve_of_budget
#check APulso.Arc.disturbance_iff
#check APulso.Arc.difference_integrated
#check APulso.Arc.compare
#check APulso.Arc.unique
#check Toromi.MildRestart.kernel
#check Toromi.TimeDuhamel.integrate_estimate
#check Toromi.TimeDuhamel.local_fixed_point
#check APulso.Forced.persistence
#check APulso.Forced.restart
#check APulso.forced_local
#check APulso.Tracks.append
#check APulso.ForcedOn.tracks_coast
#check APulso.Primitive.increment_bounds
#check APulso.Arc.track_segment
#check APulso.Mesh.h3_paid
#check APulso.Arc.h3_paid
#check APulso.forced_of_discount
#check APulso.forced_of_budget
#check APulso.Arc.replay
#check APulso.Arc.response
#check APulso.Disturbance.unique
#check APulso.forcedEndpoint
#check APulso.forcedValue_pos_iff
#check APulso.forcedSwitchOff_pos_iff
#check APulso.forcedValue_restart
#check APulso.StableTest.force
#check APulso.StableTest.edit_bound
#check APulso.Arc.observable_gap
#check APulso.replays_of_budget

-- 4. Integrated impulses and a prescribed physical clock
#check APulso.Mesh.edited
#check APulso.offset_jump
#check APulso.Mesh.track_edited
#check APulso.Mesh.edited_rate
#check APulso.Mesh.edited_limit
#check APulso.Tracks.realized_tendsto
#check APulso.Mesh.edited_tendsto
#check APulso.Mesh.accrued_gap
#check APulso.Mesh.observations
#check APulso.Mesh.realize_budget
#check APulso.Mesh.replay_tendsto

-- 5. The public record, a common intervention and a surviving low row
#check APulso.History.probe_eq_weight_iff
#check APulso.History.future_eq_iff
#check APulso.History.recover_iff
#check APulso.Modes.publicRecord
#check APulso.Modes.longTurn_record
#check APulso.Modes.exists_oblique
#check APulso.Modes.resonance_same
#check APulso.Modes.resonance_other
#check APulso.Transfer.forced
#check APulso.ForcedOn.fresh_wait
#check APulso.Modes.endpoint
#check APulso.Modes.terminal_attained
#check APulso.Modes.terminal_table

-- 6. One message before every question
#check APulso.approxWithBits_iff
#check APulso.History.room.attainedAt
#check APulso.Modes.no_fresh_memory
#check APulso.Modes.coarse_memory
#check APulso.History.quadratic_edit
#check APulso.Modes.return_concentration
#check APulso.Modes.clock_gap
#check APulso.probe_fresh_gap
#check APulso.commute_coast_param
#check APulso.History.insertedQ_displacement_tail
#check APulso.History.mixed
#check APulso.regularizing_time
#check APulso.History.replacement
#check APulso.wiener_catalogue
#check APulso.window_reader
#check APulso.message_of_finite_tests
#check APulso.physical_reader
#check APulso.History.concentration_of_no_memory
#check APulso.History.eventually_window
#check APulso.StableReader.limit_partial
#check APulso.continuous_reader
#check APulso.Arc.action_modulus
#check APulso.reader_of_budget

-- 7. A vanishing observation and its transferred effect
#check APulso.Arc.planar
#check APulso.Arc.vertical_difference
#check APulso.observable_lt_of_planar
#check APulso.Nine.parallel
#check APulso.Nine.change_system
#check APulso.Nine.test_fourier
#check APulso.Nine.test_accuracy
#check APulso.Nine.RowSystem.unique
#check APulso.Nine.driven_rows
#check APulso.Nine.return_identity
#check APulso.Nine.return_accuracy
#check APulso.Nine.side_accuracy
#check APulso.Nine.returnPulse_moment
#check APulso.Nine.returnPulse_separation
#check APulso.Nine.independent_rows
#check APulso.Nine.simultaneous_return
#check APulso.Nine.no_reader_with_rows
#check APulso.Nine.test_history_iff
#check APulso.Nine.RowSystem.order_error
#check APulso.Nine.one_clock_iff
#check APulso.Nine.Pulse.miss_finite_tests

-- 8. Finite silence, recovery with multiplicities and the collapsing scale
#check APulso.Slice.Chain.quiet_iff
#check APulso.Slice.Chain.jet_formula
#check APulso.Slice.still_example
#check APulso.Slice.Band.current
#check APulso.SlowMode.center_limit
#check APulso.Slice.Current.unique
#check APulso.Slice.Exact.evolves
#check APulso.Slice.Exact.auxiliary
#check APulso.Slice.Current.across_gap
#check APulso.Slice.Current.pivot_bound
#check APulso.Slice.Exact.Frame.transfer
#check APulso.Slice.Exact.Evolves.rows_of_jets
#check APulso.Slice.Exact.Frame.fit_zeros
#check APulso.Slice.Exact.Transfer.odd_zero_with_repeats
#check APulso.Slice.Exact.zero_test_with_repeats
#check APulso.Slice.Late.identify_mixed
#check APulso.Slice.Late.table_det
#check APulso.Slice.Late.at_dates
#check APulso.Slice.Late.release_price
#check APulso.Slice.Late.explicit_dates
#check APulso.Slice.Late.jet_det
#check APulso.Coalescing.weights_limit
#check APulso.Coalescing.scaled_iff
#check APulso.Slice.Late.design_limit
#check APulso.Slice.Late.design_coordinates
#check APulso.Slice.Late.design_iff
#check APulso.Slice.Late.release_box
#check APulso.Slice.Late.coeff_bound
#check APulso.Slice.Late.commonScales
#check APulso.Slice.Late.scale_bounds
#check APulso.Slice.Late.scale_order
