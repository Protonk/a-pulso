import Toromi.LifetimeLatticeBound
import APulso
import RestoreShear
import Freeboard

/-! A client of the public library in the order of the article.
Each check prints the statement including its hypotheses. -/

-- §1.1.1. The problem at an attained instant
-- For the row equation defining an arc see §1.3.1.
#check Toromi.SuccessorProcedure.State
#check APulso.velocity_le_wiener
#check Toromi.Lifetime.Scaling.minusOne_rows
#check Toromi.Lifetime.Scaling.wiener_rows

-- §1.1.2. Start a new clock at switch-off
#check Toromi.Lifetime.Scaling.action_rows
#check Toromi.Lifetime.observable
#check Toromi.Lifetime.observable_pos_iff_global
#check APulso.live_of_pos
#check APulso.live_of_limit_none
#check APulso.SlowMode.global_iff_limit_none
#check APulso.SlowMode.global_iff_observable_pos
#check Toromi.Lifetime.weights_vanish_at_breakdown
#check APulso.Arc.of_coast
#check Toromi.Lifetime.restart_domain
#check Toromi.MaximalFourier.restart_agrees
#check Toromi.Lifetime.action_split
#check Toromi.Lifetime.observable_restart
#check APulso.coast_h3
#check APulso.observable_eq_one_iff

-- §1.1.3. The price of a residual
#check Toromi.Lifetime.observable_lipschitz
#check Toromi.Lifetime.observable_residual

-- §1.1.4. Pair the two transport terms
#check Toromi.Lifetime.LatticeBound.lattice_sum
#check Toromi.GlobalControl.wiener_interpolation
#check Toromi.GlobalControl.wiener_mixed

-- §1.1.5. Integrate the difference of two arcs
-- The first statement prices a residual against an unforced arc.
-- The second covers two arcs under the same force (§1.3.5).
#check Toromi.Lifetime.difference_integrated
#check APulso.Arc.difference_integrated

-- §1.1.6. Stop at the first contact
#check Toromi.Lifetime.stopped_discount
#check Toromi.Lifetime.trajectory_stopped

-- §1.1.7. A small initial norm guarantees a global coast
#check APulso.Shear.wave_size
#check Toromi.Lifetime.Certificate.shear_mass
#check Toromi.GlobalControl.self_integrated
#check APulso.small_nonincreasing
#check APulso.small_dissipation
#check APulso.quadratic_tail

-- §1.1.8. Calibrate the reading on one wave
#check APulso.HeatLine.coast
#check APulso.HeatLine.reading

-- §1.2.1. Keep the signed changes
#check APulso.History
#check APulso.kick_bound
#check APulso.History.balance
#check APulso.History.bound_by_variation
#check APulso.History.variation_le_cost

-- §1.2.2. A guarantee before the first instruction
#check APulso.History.switchOff
#check APulso.History.extend_of_budget
#check APulso.schedule_of_budget

-- §1.2.3. Restore the photograph
#check APulso.Example.restore
#check APulso.Example.restore_half

-- §1.2.4. Ensure that a coast reaches its end
#check APulso.ForcedOn.coast_of_residual

-- §1.2.5. Test the far end even if arrival is uncertain
#check APulso.StableTest
#check APulso.coastValue
#check APulso.StableTest.coast_residual

-- §1.2.6. Carry the test backwards through a list
#check APulso.StableTest.coast
#check APulso.StableTest.kick
#check APulso.payoff
#check APulso.stable_payoff
#check APulso.payoff_lipschitz
#check APulso.payoff_residual

-- §1.3.1. Prescribe the force and choose the edit
#check APulso.Arc

-- §1.3.2. Price the part already travelled
#check APulso.ForcedOn.increment
#check APulso.ForcedOn.switchOff

-- §1.3.3. Reserve a kick before choosing it
#check APulso.Arc.reserve_of_budget

-- §1.3.4. Recover the equation for a disturbance
#check APulso.Arc.disturbance_iff
#check APulso.Trip.neg_left
#check APulso.Trip.neg_right

-- §1.3.5. Compare two paths under the same force
#check APulso.Arc.compare
#check APulso.Arc.unique
#check APulso.Disturbance.unique

-- §1.3.6. A local time from bounds at order three
-- The local theorem uses §§1.3.7–1.3.9.
#check APulso.Forced.linear_bound
#check APulso.forced_local

-- §1.3.7. Integrate the smoothed product
#check Toromi.MildRestart.kernel
#check Toromi.TimeDuhamel.integrate_estimate

-- §1.3.8. Construct the local solution at order three
#check Toromi.TimeDuhamel.local_fixed_point

-- §1.3.9. Restart from every point of the local solution
#check APulso.Forced.persistence
#check APulso.Forced.restart

-- §1.3.10. Join two comparison estimates
#check APulso.Tracks.append

-- §1.3.11. Change the target discount for one coast
#check APulso.ForcedOn.tracks_coast

-- §1.3.12. Measure the impulse held for a cell
#check APulso.Primitive.increment_bounds

-- §1.3.13. Subtract the impulse still due
#check APulso.Arc.track_segment

-- §1.3.14. Approximate an attained arc by a schedule
-- APulso.Arc.approximations supplies the histories used in §1.3.15.
-- For convergence along those histories see APulso.Mesh.observations in §1.4.4.
#check APulso.Arc.approximations

-- §1.3.15. Bound the strong norm at an attained endpoint
#check APulso.Mesh.h3_paid
#check APulso.Arc.h3_paid

-- §1.3.16. Continue under a uniform lower bound
#check APulso.forced_of_discount
#check APulso.forced_of_budget

-- §1.3.17. Reach the horizon from an original arc
#check APulso.Arc.replay
#check APulso.Arc.replay_compare
#check APulso.Arc.response

-- §1.3.18. Keep the attainment test separate
#check APulso.forcedEndpoint
#check APulso.forcedEndpoint_eq_none_iff
#check APulso.forcedEndpoint_isSome_iff
#check APulso.forcedValue_pos_iff
#check APulso.forcedSwitchOff_pos_iff
#check APulso.forcedValue_restart

-- §1.3.19. Transport a stable test under a force
-- Arc.observable_gap compares the two discounted readings.
-- Arc.weighted_observable_gap puts one discount on the difference of fresh readings.
#check APulso.StableTest.force
#check APulso.Arc.observable_gap
#check APulso.Arc.weighted_observable_gap

-- §1.3.20. Reserve one edit at any date
#check APulso.StableTest.edit_bound
#check APulso.replays_of_budget

-- §1.4.1. Insert an edit into the partition
#check APulso.Mesh.edited

-- §1.4.2. Carry the unpaid impulse through the edit
#check APulso.offset_jump
#check APulso.Mesh.track_edited

-- §1.4.3. Convergence of the fresh reading
#check APulso.Mesh.edited_rate
#check APulso.Mesh.edited_limit
#check APulso.Tracks.realized_tendsto
#check APulso.Mesh.edited_tendsto

-- §1.4.4. Read the action inside a cell
#check APulso.Mesh.accrued_gap
#check APulso.Mesh.observations

-- §1.4.5. Run every partition under the budget
#check APulso.Mesh.realize_budget
#check APulso.Mesh.replay_tendsto

-- §1.5.1. Recover exactly the velocity and the action
#check APulso.History.probe_eq_weight_iff
#check APulso.History.future_eq_iff
#check APulso.History.recover_iff

-- §1.5.2. Ask one question after erasing the instructions
-- Modes.terminal_table in §1.5.7 gives the answers for this record.
#check APulso.Modes.publicRecord
#check APulso.Modes.terminal_certificates

-- §1.5.3. Give many directions the same record
#check APulso.Modes.exists_oblique
#check APulso.Modes.longTurn_record

-- §1.5.4. Select one direction with a kick
#check APulso.Modes.terminal_attained
#check APulso.Modes.resonance_same
#check APulso.Modes.resonance_other

-- §1.5.5. Control the residual on the entire second coast
#check APulso.Transfer.forced

-- §1.5.6. Bound the price uniformly over continuations
-- Use payoff_residual and payoff_lipschitz from §1.2.6.
-- Modes.endpoint in §1.5.7 uses Modes.closing for the final kick.
#check APulso.Modes.closing

-- §1.5.7. Recover the fresh answer after any wait
#check APulso.ForcedOn.fresh_wait
#check APulso.Modes.endpoint
#check APulso.Modes.terminal_table

-- §1.6.1. Reserve an edit before writing the message
#check APulso.History.room.attainedAt
#check APulso.History.room.fresh_at_stamp

-- §1.6.2. Decide which histories can share a word
#check APulso.approxWithBits_iff

-- §1.6.3. Defeat every finite width at one tolerance
-- The first half of Modes.fresh_scale gives the coarse bound of §1.6.6.
#check APulso.record_radius
#check APulso.narrow_lt
#check APulso.name_rows
#check APulso.Modes.name_returns
#check APulso.Modes.no_fresh_memory
#check APulso.Modes.fresh_scale

-- §1.6.4. Fix the finishing time before the width
#check APulso.Modes.ReturnsAt
#check APulso.Modes.AfterRest.record
#check APulso.Modes.AfterRest.fresh
#check APulso.Modes.finish_at
#check APulso.Modes.no_fresh_memory_at

-- §1.6.5. Fix both the edit and the finish
#check APulso.Modes.Around
#check APulso.Modes.Around.edit_date
#check APulso.Modes.Around.fresh_at
#check APulso.Modes.wait_resolution
#check APulso.Modes.no_fresh_memory_between
#check APulso.History.room.fresh_at_end

-- §1.6.6. Answer at coarser tolerance with one constant
#check APulso.History.quadratic_edit
#check APulso.Modes.coarse_memory
#check APulso.Modes.return_concentration

-- §1.6.7. Bound the action on every short interval
-- See physical_reader in §1.6.16 for the positive assertion.
#check APulso.History.concentration_of_no_memory

-- §1.6.8. Keep the exact time of the intervention
#check APulso.Modes.clock_gap

-- §1.6.9. Remove the discount from a comparison
#check APulso.probe_fresh_gap

-- §1.6.10. Move a fixed kick through the schedule
#check APulso.commute_coast_param
#check APulso.History.insertedQ_displacement_tail

-- §1.6.11. Let the kick evolve by itself
#check APulso.History.mixed

-- §1.6.12. Choose a time from the kick alone
#check APulso.regularizing_time

-- §1.6.13. Decide what the message must supply
#check APulso.History.replacement

-- §1.6.14. Make a finite catalogue of kicks
#check APulso.wiener_catalogue

-- §1.6.15. Encode the marked cuts in one finite word
#check APulso.window_reader

-- §1.6.16. Use the same reader at all physical times
#check APulso.message_of_finite_tests
#check APulso.physical_reader

-- §1.6.17. Transfer the action bound to fine schedules
#check APulso.History.eventually_window

-- §1.6.18. Choose the message before taking the limit
#check APulso.StableReader.limit_partial
#check APulso.continuous_reader

-- §1.6.19. Supply a common modulus from the force budget
#check APulso.Arc.action_modulus
#check APulso.reader_of_budget

-- §1.7.1. Keep the difference vertical
#check APulso.Arc.planar
#check APulso.Arc.vertical_difference
#check APulso.Vertical.nonlinear_eq

-- §1.7.2. Scale only the vertical input
#check APulso.Arc.vertical_scale
#check APulso.observable_pos_of_arcs
#check APulso.observable_pos_verticalScale
#check APulso.forced_of_vertical
#check APulso.vertical_on

-- §1.7.3. Compare fresh readings by orthogonality
#check APulso.observable_pos_of_planar
#check APulso.observable_lt_of_planar

-- §1.7.4. Replay one push in two orientations
#check APulso.Nine.parallel
#check APulso.Nine.parallel_positive
#check APulso.Nine.transverse_all

-- §1.7.5. Identify the two driven rows
#check APulso.Nine.change_system
#check APulso.Nine.test_fourier

-- §1.7.6. Uniqueness in a whole band of rows
-- The accumulated coupling bounds a whole family. For uniqueness the
-- source must first cancel in the difference. See scaled_envelope in §1.19.8.
#check APulso.RowEnvelope.bound
-- RowSystem.unique assumes |ε| (H − τ) < 1. At arbitrary amplitude the
-- bounded difference vanishes by Slice.Strip.silent. See also Thread.rows_of_law in §1.9.26.
#check APulso.Slice.Strip.silent
#check APulso.Nine.RowSystem.unique

-- §1.7.7. Recover two complex coefficients from one real number
-- The smallness condition in driven_rows is absent from Thread.shape below.
#check APulso.Nine.driven_rows
#check APulso.Thread.shape

-- §1.7.8. Bound the difference from direct heat response
#check APulso.Nine.test_accuracy

-- §1.7.9. Read the transferred signal in rows zero and two
#check APulso.Nine.return_identity
#check APulso.Nine.return_accuracy
#check APulso.Nine.side_accuracy

-- §1.7.10. Cancel the direct response while retaining a transfer
#check APulso.Nine.returnPulse_moment
#check APulso.Nine.returnPulse_separation
#check APulso.Nine.independent_rows

-- §1.7.11. Cancel both actual driven rows at a prescribed kick
#check APulso.Nine.simultaneous_return

-- §1.7.12. What the shared observations cannot determine
#check APulso.Nine.no_reader_with_rows

-- §1.7.13. Recover the profile from a signed trace
#check APulso.Nine.test_history_iff

-- §1.7.14. Read the coefficients by varying the kick
#check APulso.Nine.RowSystem.order_error
#check APulso.Nine.one_clock_iff

-- §1.7.15. Defeat a finite list of terminal experiments
#check APulso.Nine.Pulse.miss_finite_tests

-- §1.7.16. Bound what a later crossing can undo
-- Nine.Spread.late_bound supplies the upper bound in the proof of high_orders_positive (§1.7.17).
#check APulso.Nine.Spread.late_bound

-- §1.7.17. Preserve the sign of the earlier signal at high orders
#check APulso.Nine.high_orders_positive
#check APulso.Nine.first_difference

-- §1.8.1. What the slabs measure
-- In still_example (§1.8.2) set K = N = 1 and use m for the distance to the initial rows.

-- §1.8.2. Delay the first visible derivative
#check APulso.Slice.Chain.quiet_iff
#check APulso.Slice.Chain.jet_formula
#check APulso.Slice.still_example

-- §1.8.3. Fix the wind before choosing the input modes
#check APulso.Slice.Band.shear_global
#check APulso.Slice.Band.pair_global
#check APulso.Slice.Late.release_global

-- §1.8.4. Prove that the limiting amplitude exists
#check APulso.Slice.Band.current
#check APulso.Slice.Current.unique
#check APulso.SlowMode.center_limit

-- §1.8.5. Write the observations as linear functions of the input
#check APulso.Slice.Exact.evolves
#check APulso.Slice.Exact.auxiliary
#check APulso.Slice.Late.release_derivative

-- §1.8.6. Invert every leading square block
#check APulso.Slice.Current.across_gap

-- §1.8.7. Turn a stationary fitted coefficient into a zero
#check APulso.Slice.Exact.Frame.transfer

-- §1.8.8. Read the zeros supplied by the endpoints
#check APulso.Slice.Current.pivot_bound

-- §1.8.9. Carry a repeated date through the fits
#check APulso.Slice.Exact.Evolves.rows_of_jets
#check APulso.Slice.Exact.Frame.fit_zeros

-- §1.8.10. Count the zeros and recover the input
#check APulso.Slice.Exact.Transfer.odd_zero_with_repeats
#check APulso.Slice.Exact.Transfer.odd_zero_finite
#check APulso.Slice.Exact.zero_test_with_repeats
#check APulso.Slice.Exact.zero_test_finite
#check APulso.Slice.Late.identify_mixed
#check APulso.Slice.Late.identify_finite
#check APulso.Slice.Late.identify_at_time

-- §1.8.11. Fit a nonzero invisible input inside the budget
#check APulso.Slice.Late.release_price
#check APulso.Slice.Late.release_box
#check APulso.Slice.Late.coeff_bound
#check APulso.Slice.Late.miss_one_fewer

-- §1.8.12. Choose one scale for every target at fixed dates
#check APulso.Slice.Late.table_det
#check APulso.Slice.Late.at_dates
#check APulso.Slice.Late.explicit_dates

-- §1.8.13. Turn nearby dates into derivatives
#check APulso.Slice.Late.jet_det
#check APulso.Coalescing.weights_limit
#check APulso.Coalescing.scaled_iff

-- §1.8.14. Find the surviving direction in the inverse
#check APulso.Slice.Late.design_limit
#check APulso.Slice.Late.design_coordinates
#check APulso.Slice.Late.design_iff

-- §1.8.15. Prove the sharp power of the spacing
#check APulso.Slice.Late.commonScales
#check APulso.Slice.Late.scale_bounds
#check APulso.Slice.Late.scale_order

-- §1.9.1. Two drives give the same labeled motion
#check APulso.Thread.P_deriv
#check APulso.Thread.a_deriv
#check APulso.Thread.a'_cont
#check APulso.Thread.drive_half
#check APulso.Thread.after
#check APulso.Thread.original_follows
#check APulso.Thread.original_returns
#check APulso.Thread.position_at_push

-- §1.9.2. Integrating the paths after the push
#check APulso.Thread.blue_at_push
#check APulso.Thread.gold_follows
#check APulso.Thread.blue_follows
#check APulso.Thread.same_overhead

-- §1.9.3. Cutting both drives at the push
#check APulso.Thread.early_arc
#check APulso.Thread.early_follows
#check APulso.Thread.same_velocity
#check APulso.Thread.different_heights
#check APulso.Thread.gold_eq_early_iff
#check APulso.Thread.early_readings

-- §1.9.4. The equation for the central coefficient
-- In ThreadRows.lean, dF and dD give the equations used in four_negative (§1.9.8).

-- §1.9.5. Removing the unknown slope
-- See tail_bound and prefix_bound in the same proof in ThreadRows.lean.

-- §1.9.6. How far away a negative peak must be
#check APulso.chord_bound
#check APulso.negative_peak_distance

-- §1.9.7. A clamped start forces a positive finish or silence
#check APulso.zero_of_prefix_curvature

-- §1.9.8. One coefficient orders the two fresh readings
#check APulso.Nine.RowSystem.four_negative
#check APulso.Nine.four_center
#check APulso.Nine.four_survives
#check APulso.Nine.rotate_four_window
#check APulso.Nine.RowSystem.four_detect
#check APulso.Nine.rotate_four
#check APulso.Thread.separation

-- §1.9.9. Can the thread miss the field?
#check APulso.Thread.Shape.opposite
#check APulso.Thread.profile_opposite
#check APulso.Thread.blue_opposite
#check APulso.Thread.at_switch

-- §1.9.10. Three tests for return to the shear
#check APulso.Thread.terminal_tests

-- §1.9.11. Recover one half of the moving thread from the other
#check APulso.Thread.blue_mirror
#check APulso.Thread.rise_mirror
#check APulso.Thread.height_mirror

-- §1.9.12. Locating the two lights in phase
-- ThreadLights.lean uses this estimate in positioning.
#check APulso.Thread.decay_bounds

-- §1.9.13. The error seen from the trough
-- See weighted_error and error_estimate in ThreadLights.lean (§1.9.18).
#check APulso.Thread.blue_trough

-- §1.9.14. Moving the observation weights back through the rows
-- ThreadBudget.lean uses the differential inequality in row_cost.
#check APulso.Thread.departure_law

-- §1.9.15. Summing without a boundary term
#check APulso.row_balance
#check APulso.Thread.transfer_budget

-- §1.9.16. Two polynomial weights
#check APulso.Thread.u_bound
#check APulso.Thread.v_bound
#check APulso.Thread.q_bound

-- §1.9.17. Evaluating the weighted impulse
#check APulso.Thread.moment

-- §1.9.18. The signs persist through switch-off
#check APulso.Thread.departure_bound
#check APulso.Thread.lights_of_departure
#check APulso.Thread.blue_coasts
#check APulso.Thread.paired_replay
#check APulso.Thread.markers
#check APulso.Thread.marked_window
#check APulso.Thread.marked_coast

-- §1.9.19. One velocity and two permanent heights
-- For the recurrence (8) see Seed.recursion in §1.9.23. The result is two_pulses in §1.9.30.

-- §1.9.20. Weights for the infinite descent
#check APulso.Erase.W_next
#check APulso.Erase.W_drop

-- §1.9.21. Paying for a time derivative
#check APulso.Erase.link_bound
#check APulso.Erase.Controlled.step

-- §1.9.22. Starting with one smooth pulse
#check APulso.Erase.valid

-- §1.9.23. Solving all the row equations at once
-- Lean index m represents U at index m+1.
#check APulso.Erase.Seed.solved
#check APulso.Erase.Seed.recursion

-- §1.9.24. The moments survive every correction
#check APulso.Erase.mass_pos
#check APulso.Erase.lower
#check APulso.Erase.upper

-- §1.9.25. The original wave left by a single pulse
#check APulso.Erase.row_law
#check APulso.Erase.zero_law
#check APulso.Erase.wave_der
#check APulso.Erase.wave_late
#check APulso.Erase.remnant_pos
#check APulso.Erase.remnant_cap

-- §1.9.26. Identifying the constructed rows with the fluid
#check APulso.Thread.rows_of_law
#check APulso.Erase.System.rows
#check APulso.Erase.System.follows
#check APulso.Erase.System.terminal
#check APulso.Erase.System.replay

-- §1.9.27. What gold retains
#check APulso.Erase.centre_lower
#check APulso.Erase.gold_estimate
#check APulso.Erase.displacement_late

-- §1.9.28. What blue retains
#check APulso.Thread.Shape.at_zero
#check APulso.Erase.blue_estimate

-- §1.9.29. Closing both velocities with the same two pulses
#check APulso.Erase.System.combine
#check APulso.Erase.closed
#check APulso.Erase.Separation.coast
#check APulso.Erase.Separation.fresh

-- §1.9.30. Fix the dates before prescribing the distance
#check APulso.Erase.dominates
#check APulso.Erase.opposite
#check APulso.Erase.heights
#check APulso.Erase.prescribe
#check APulso.Erase.changes_sign
#check APulso.Erase.two_pulses
#check APulso.Erase.unit_gap

-- §1.10.1. Which labels suffice by reflection?
#check APulso.Thread.Covers
#check APulso.Thread.Covers.determine
#check APulso.Thread.covers_half
#check APulso.Thread.covers_open_half
#check APulso.Thread.not_covers_middle
#check APulso.Thread.invisible_with_endpoints

-- §1.10.2. What opposite speeds leave free
#check APulso.Thread.tracer_follows
#check APulso.Thread.rise_at_tracer
#check APulso.Thread.rise_mirror
#check APulso.Thread.tracer_pair
#check APulso.Thread.free_heights

-- §1.10.3. The single unknown in a blue movie
#check APulso.Nine.transverse_all
#check APulso.Erase.unedited
#check APulso.Thread.movie_at_push
#check APulso.Thread.movie_follows
#check APulso.Thread.movie_blue
#check APulso.Thread.movie_height
#check APulso.Thread.movie_mirror
#check APulso.Thread.rise_label_cont
#check APulso.Thread.rise_integral_cont
#check APulso.Thread.movie_cont
#check APulso.Thread.Covers.frame
#check APulso.Thread.SameSpeeds
#check APulso.Thread.Covers.speeds
#check APulso.Thread.Covers.height_gap

-- §1.10.4. Change the past and keep the replay
#check APulso.Thread.shift_prefix
#check APulso.Thread.shift_movie

-- §1.10.5. One lifted height at any clock
#check APulso.Thread.Covers.one_height_iff
#check APulso.Thread.readHeight
#check APulso.Thread.readHeight_error
#check APulso.Thread.readHeight_max

-- §1.10.6. Two positions without a turn count
#check APulso.Thread.wrapped
#check APulso.Thread.wrapped_eq
#check APulso.Thread.quarter_irrational
#check APulso.Thread.Covers.two_wrapped
#check APulso.Thread.one_wrapped

-- §1.10.7. How close can two different records be?
#check APulso.Thread.near_turns
#check APulso.Thread.wrapped_unbounded

-- §1.10.8. Fit the possible readings into a semicircle
#check APulso.Thread.circularGap
#check APulso.Thread.gain
#check APulso.Thread.marker
#check APulso.Thread.marker_spec
#check APulso.Thread.recover_displacement
#check APulso.Thread.Covers.calibrated
#check APulso.Thread.Covers.calibrated_max

-- §1.10.9. No single marker can do better
#check APulso.Thread.sharp_marker

-- §1.11.1. Replace a participant by its recording
#check APulso.Trip.initial
#check APulso.Trip.a
#check APulso.Trip.live
#check APulso.Trip.outlasts
#check APulso.Trip.amplification

-- §1.11.2. Every planar coast lasts forever
#check APulso.Planar.coast
#check Toromi.PeriodicL2.self_advection
#check Toromi.FlowEnergy.kinetic_derivative
#check Toromi.GlobalControl.enstrophy_stretch
#check APulso.Planar.enstrophy_rate
#check APulso.Planar.global
#check APulso.Planar.live
#check APulso.Trip.reached

-- §1.11.3. Two parts of one fluid
#check APulso.Trip.EvenY.propagates
#check APulso.Trip.initial_even
#check APulso.Trip.E
#check APulso.Trip.O
#check APulso.Trip.split
#check APulso.Trip.E_initial
#check APulso.Trip.O_initial
#check APulso.Trip.shear_coast
#check APulso.Trip.playback
#check APulso.Trip.recorded
#check APulso.Trip.recorded_parts
#check APulso.Trip.receiving_equation
#check APulso.Trip.kick_velocity

-- §1.11.4. What the kick makes in the other part
#check APulso.Trip.generated
#check APulso.Trip.outgoing
#check APulso.Trip.outgoing_rate
#check APulso.Trip.early_upper

-- §1.11.5. Measure the contribution that comes back
#check APulso.Trip.returning
#check APulso.Trip.retained_deriv
#check APulso.Trip.return_re
#check APulso.Trip.returning_zero
#check APulso.Trip.returning_rate
#check APulso.Trip.field_deriv
#check APulso.Trip.second_rate
#check APulso.Trip.opening
#check APulso.Trip.recorded_rates
#check APulso.Trip.early_return

-- §1.11.6. Can a later transfer erase the advantage?
#check APulso.Trip.balance
#check APulso.Trip.weighted
#check APulso.Trip.initial_balance
#check APulso.Trip.dissipation
#check APulso.Trip.weighted_rate
#check APulso.Trip.weighted_anti
#check APulso.Trip.weighted_strict
#check APulso.Trip.paid

-- §1.11.7. Read the loss in the original wave
#check APulso.Trip.kick_real
#check APulso.Trip.kick_row
#check APulso.Trip.c
#check APulso.Trip.spectrum
#check APulso.Trip.envelope
#check APulso.Trip.signed
#check APulso.Trip.outlasts
#check APulso.Trip.live_vs_recorded

-- §1.11.8. Follow the two neighbouring rows
#check APulso.Trip.b
#check APulso.Trip.a_transfer
#check APulso.Trip.b_transfer
#check APulso.Trip.read_cont
#check APulso.Trip.rates

-- §1.11.9. How large can the disturbance grow?
#check APulso.Trip.shear_load
#check APulso.Trip.damped_work_rate
#check APulso.Trip.work_rate
#check APulso.Trip.disturbance_rate
#check APulso.Trip.disturbance_bound
#check APulso.Trip.kick_disturbance
#check APulso.Trip.weak_shear
#check APulso.Trip.control

-- §1.11.10. Bound the remaining interactions
#check APulso.Trip.nonlinear
#check APulso.Trip.errors
#check APulso.Trip.oriented
#check APulso.Trip.gain_rates

-- §1.11.11. Above the starting amplitude
#check APulso.Trip.gain
#check APulso.Trip.amplification

-- §1.12.1. Keep the force and change the motion past it
#check APulso.Frame.moving
#check APulso.Frame.moving_mode
#check APulso.Frame.moving_velocity
#check APulso.Frame.moving_size
#check APulso.Frame.uniform_test

-- §1.12.2. Integrate one row before taking its size
#check APulso.Frame.exists_direction
#check APulso.Frame.moving_continuous
#check APulso.quadratic_uniform
#check APulso.Frame.uniform_moment
#check APulso.Frame.impulse_small
#check APulso.Frame.input_small

-- §1.12.3. Subtract the accumulated impulse
#check APulso.impulseRate
#check APulso.impulse_integral
#check APulso.Arc.impulse_test

-- §1.12.4. Restore the discount
#check APulso.impulse_discount
#check APulso.Arc.impulse_test_value
#check APulso.Frame.test_window

-- §1.12.5. Choose one cut for every later observation
#check APulso.coastValue_split
#check APulso.Arc.coast_cost
#check APulso.Arc.late_test
#check APulso.small_tail
#check APulso.extend_test_window

-- §1.12.6. What if the forced path stops early?
#check APulso.forced_test_of_prefixes
#check APulso.coastValue_observable
#check APulso.Frame.uniform_value
#check APulso.GlobalArc
#check APulso.globalArc_of_prefixes
#check APulso.Frame.global_above

-- §1.12.7. Test the distance to the answer
#check APulso.deficit
#check APulso.stable_deficit
#check APulso.Frame.tracking
#check APulso.Frame.uniform_payoff

-- §1.12.8. Recover the lifetime reading
#check APulso.Frame.floorValue
#check APulso.Frame.uniform_floor
#check APulso.Frame.positive_iff_floor

-- §1.12.9. Return to the laboratory
#check APulso.Frame.moving_continuous3
#check APulso.Frame.moving_field
#check APulso.Frame.drift
#check APulso.Frame.affinePressure
#check APulso.Frame.LabMotion
#check APulso.Frame.balance
#check APulso.Frame.laboratory
#check APulso.Frame.moving_weight
#check APulso.Frame.global_lab

-- §1.13.1. What changes if we remove the recipient?
#check APulso.Brocot.gain_rate
#check APulso.Brocot.rowWork_sum_zero
#check APulso.Brocot.omitRows_apply
#check APulso.Brocot.Rows.pair
#check APulso.Brocot.omitRows
#check APulso.Brocot.omitRows_pair_apply
#check APulso.Brocot.keepRows
#check APulso.Brocot.keepRows_apply
#check APulso.Brocot.keepRows_pair
#check APulso.Brocot.rate_change
#check APulso.Brocot.outsideReceipt_sum
#check APulso.Brocot.pair_sum
#check APulso.Brocot.single_row_receipt
#check APulso.Brocot.outsideReceipt_pos_iff
#check APulso.Brocot.early_difference
#check APulso.Brocot.single_row_difference

-- §1.13.2. What an empty row can report
#check APulso.Phase.triad_global
#check APulso.Phase.triad_gains
#check APulso.Phase.oblique_work
#check APulso.Phase.launch_rise
#check APulso.Phase.erase_oblique
#check APulso.Phase.recoil
#check APulso.Phase.fresh_row
#check APulso.Phase.next_speed
#check APulso.Phase.next_power

-- §1.13.3. Receiving and passing on
#check APulso.Phase.global
#check APulso.Phase.live
#check APulso.Relay.wave_law
#check APulso.Relay.opening
#check APulso.Relay.power_rate
#check APulso.Relay.reverse_flux
#check APulso.Relay.scaled
#check APulso.Relay.simultaneous

-- §1.13.4. Keep the phases fixed
#check APulso.Relay.b_bound
#check APulso.Relay.b_rate
#check APulso.Relay.flux_eq

-- §1.13.5. Keep the rows in order
#check APulso.Relay.relay_cone
#check APulso.Relay.flux_at_zero
#check APulso.Relay.immediate
#check APulso.Relay.flux_decay

-- §1.13.6. How much can a list of rows see?
#check APulso.Brocot.opening
#check APulso.Brocot.start
#check APulso.Brocot.late_responses

-- §1.13.7. A slope bound for reaching the horizon
#check APulso.frozen_coast_of_masses
#check APulso.Brocot.low_sum
#check APulso.Brocot.high_sum
#check APulso.Brocot.coast_of_slope
#check APulso.Brocot.last_large

-- §1.13.8. Find a rapid rise strictly before the last test
#check APulso.Brocot.gain_sum
#check APulso.Brocot.slope_rate
#check APulso.Brocot.little_left
#check APulso.Brocot.rate_witness
#check APulso.Brocot.late_rise

-- §1.13.9. Bound the contribution of one growing row
#check APulso.Brocot.bill_sum
#check APulso.Brocot.part_bound
#check APulso.Brocot.full_bound
#check APulso.Brocot.gain_bound
#check APulso.Brocot.mixed_mode

-- §1.13.10. Erase the whole list
#check APulso.Brocot.mixed_bound
#check APulso.Brocot.exchange
#check APulso.Brocot.after_omission

-- §1.13.11. Fix the observer and vary the recipient
#check APulso.Brocot.response_budget

-- §1.13.12. Choose the instant before the list
#check APulso.Brocot.distributed
#check APulso.Brocot.late_responses
#check APulso.Brocot.beyond_list

-- §1.14.1. Move the pair by what it receives
#check APulso.Brocot.effect
#check APulso.Brocot.effect_step
#check APulso.Brocot.effect_presence
#check APulso.Brocot.input_unchanged
#check APulso.Brocot.effect_sum
#check Toromi.OpeningWeight.coefficient_right
#check APulso.Brocot.motionWork_inner
#check APulso.Brocot.motionWork_gain
#check APulso.Brocot.motionEffect_sum

-- §1.14.2. One more reading in a shear
#check APulso.Interference.Launch.global
#check APulso.Interference.Launch.live
#check APulso.Interference.Launch.load_eq
#check APulso.Interference.Launch.speed_eq
#check APulso.Interference.Launch.effect_eq
#check APulso.Interference.Launch.masked
#check APulso.Interference.Launch.load_without
#check APulso.Interference.Launch.recover

-- §1.14.3. Agree at every row
-- false selects the minus launch and true the plus launch.
#check APulso.Interference.launch
#check APulso.Interference.same_power
#check APulso.Interference.same_gain
#check APulso.Interference.same_masked_gain
#check APulso.Interference.expand_load
#check APulso.Interference.same_input

-- §1.14.4. The two possible directions
#check APulso.Interference.gains
#check APulso.Interference.growing
#check APulso.Interference.rising
#check APulso.Interference.readings
#check APulso.Interference.helps
#check APulso.Interference.opposite
#check APulso.Interference.extra_reading

-- §1.14.5. Let the observer know the recipient
-- late_spread chooses the date. The consequences for every choice
-- of lists are methods of Spread, checked under §§1.14.6–9.
#check APulso.Brocot.Spread
#check APulso.Brocot.late_spread

-- §1.14.6. Choose many growing rows at one instant
#check APulso.Brocot.inputSquares
#check APulso.Brocot.inputSquares_sum
#check APulso.Brocot.spread_outside
#check APulso.Brocot.Spread.grows
#check APulso.Brocot.Spread.interference

-- §1.14.7. Use the same sum on both sides
#check APulso.Brocot.incoming_sum
#check APulso.Brocot.incoming_sq_sum
#check APulso.Brocot.Spread.receives
#check APulso.Brocot.effect_bound
#check APulso.Brocot.effect_list
#check APulso.Brocot.inputEffect_sum
#check APulso.Brocot.Spread.sends_input
#check APulso.Brocot.Spread.sends

-- §1.14.8. Leave the observer out of the first calculation
#check APulso.Brocot.directReturn
#check APulso.Brocot.input_without
#check APulso.Brocot.motion_without
#check APulso.Brocot.directReturn_bound

-- §1.14.9. What survives the omission?
#check APulso.Brocot.Spread.small_return
#check APulso.Brocot.Spread.through_input
#check APulso.Brocot.Spread.through_motion

-- §1.15.1. Two ways to supply a row
#check APulso.Brocot.drawdown
#check APulso.Brocot.drawdown_sum
#check APulso.Brocot.positive_work_sum
#check APulso.Brocot.donor_signs

-- §1.15.2. A donor whose motion helps the growing row
#check APulso.Interference.Donor.exampleData
#check APulso.Interference.Donor.global
#check APulso.Interference.Donor.gains
#check APulso.Interference.Donor.work
#check APulso.Interference.Donor.rising
#check APulso.Interference.Donor.shrinking_supply
#check APulso.Interference.Donor.readings
#check APulso.Interference.Donor.no_overlap

-- §1.15.3. What a unit of work at high frequency can do
#check APulso.Brocot.wiener_interpolation
#check APulso.Brocot.nonlinear_slope

-- §1.15.4. A bound by negative work alone
#check APulso.Brocot.drawdown_bound
#check APulso.Brocot.drawdown_cont
#check APulso.Brocot.drawdown_log
#check APulso.Brocot.drawdown_unbounded

-- §1.15.5. Could the donors have been shrinking all along?
#check APulso.Brocot.coveredWork
#check APulso.Brocot.coveredWork_bound
#check APulso.Brocot.excess
#check APulso.Brocot.excess_le
#check APulso.Brocot.excess_unbounded
#check APulso.Brocot.grew_before
#check APulso.Brocot.donor_history

-- §1.15.6. Choose one date for both tests
#check APulso.Brocot.late_rise_below
#check APulso.Brocot.large_drawdown
#check APulso.Brocot.late_supply

-- §1.15.7. Sum over the helpers of one recipient
#check APulso.Brocot.presence_inputs
#check APulso.Brocot.presence_sum
#check APulso.Brocot.presence_list

-- §1.15.8. The cost of the earlier velocity
#check APulso.Brocot.presenceCost
#check APulso.Brocot.presenceCost_sum
#check APulso.Brocot.presenceCost_bound
#check APulso.Brocot.presence_envelope
#check APulso.Brocot.coveredPresence
#check APulso.Brocot.coveredPresence_bound

-- §1.15.9. Who has already grown?
#check APulso.Brocot.Supplied
#check APulso.Brocot.supplied_outside
#check APulso.Brocot.Supplied.spread
#check APulso.Brocot.Supplied.small
#check APulso.Brocot.Supplied.helper
#check APulso.Brocot.Supplied.helper_history

-- §1.16.1. Change the row before the helper
-- The Boolean full selects h = 2 when true and h = 1 when false.
#check APulso.Interference.Relay.launch
#check APulso.Interference.Relay.global
#check APulso.Interference.Relay.sent
#check APulso.Interference.Relay.work
#check APulso.Interference.Relay.gains
#check APulso.Interference.Relay.rising
#check APulso.Interference.Relay.readings
#check APulso.Interference.Relay.no_direct

-- §1.16.2. Compare three totals
#check APulso.Brocot.orderedWork_sum
#check APulso.Brocot.orderedWork_swap
#check APulso.Brocot.orderedWork_summable
#check APulso.Brocot.work_difference
#check APulso.Brocot.overlap_sum
#check APulso.Brocot.growingWork_sum
#check APulso.Brocot.lost_on_nongrowing
#check APulso.Brocot.direct_of_totals
#check APulso.Brocot.direct_of_drawdown
#check APulso.Interference.Relay.totals

-- §1.16.3. Count both inputs to the same transfer
#check APulso.Brocot.sameSide
#check APulso.Brocot.combined_inputs
#check APulso.Brocot.donor_test
#check APulso.Brocot.donor_of_sameSide_lt
#check APulso.Brocot.cost_of_no_direct
#check APulso.Brocot.assigned_sum
#check APulso.Brocot.uncovered_total_le
#check APulso.Brocot.compensated_paid
#check APulso.Brocot.compensation_le_overlap
#check APulso.Brocot.some_donor_helps
#check APulso.Interference.Relay.equality

-- §1.16.4. Look outside the occupied rows
#check APulso.Brocot.empty_work_rate
#check APulso.Brocot.empty_gain_rate
#check APulso.Brocot.empty_effect_rate
#check APulso.Brocot.direct_after_erasure
#check APulso.Interference.Relay.vacant
#check APulso.Interference.Relay.rates
#check APulso.Interference.Relay.immediately

-- §1.16.5. Many recipients with many donors
#check APulso.Brocot.DirectlySupplied
#check APulso.Brocot.DirectlySupplied.donor
#check APulso.Brocot.DirectlySupplied.history
#check APulso.Brocot.ManyDirect
#check APulso.Brocot.direct_of_uncovered
#check APulso.Brocot.direct_of_integrable_overlap
#check APulso.Brocot.direct_of_overlap

-- §1.16.6. A test on a finite band
#check APulso.Brocot.bandSlope_sum
#check APulso.Brocot.bandGain_sum
#check APulso.Brocot.meter_balance
#check APulso.Brocot.direct_outside
#check APulso.Brocot.band_tail
#check APulso.Brocot.rising_loss
#check APulso.Brocot.rising_band

-- §1.16.7. A rise inside the band
#check APulso.Brocot.low_visit
#check APulso.Brocot.band_crossing

-- §1.16.8. The price of avoiding direct help
#check APulso.Brocot.band_witness
#check APulso.Brocot.late_band
#check APulso.Brocot.late_donors
#check APulso.Brocot.direct_of_majorant
#check APulso.Brocot.uncovered_of_avoidance
#check APulso.Brocot.price_of_avoidance

-- §1.17.1. Two rates with the same loss
#check APulso.Trip.retained_deriv_at
#check APulso.Brocot.input_deriv
#check APulso.Brocot.removed_deriv
#check APulso.Brocot.effect_eq_removed
#check APulso.Brocot.gain_deriv
#check APulso.Brocot.help_deriv

-- §1.17.2. How much motion can remain?
#check APulso.Brocot.gainDrive_eq
#check APulso.Brocot.helpDrive_eq
#check APulso.Brocot.drive_bounds
#check APulso.Brocot.direct_of_drives
#check APulso.Brocot.direct_at_balance
#check APulso.Brocot.damped_lower
#check APulso.Brocot.direct_in_window

-- §1.17.3. A row moving at zero gain
#check APulso.Interference.Cosine.Profile.core
#check APulso.Interference.Cosine.Profile.global
#check APulso.Interference.Cosine.Profile.chain
#check APulso.Interference.Cosine.Profile.Agrees.inputs
#check APulso.Interference.Cosine.Profile.Agrees.gap
#check APulso.Interference.Cosine.Profile.Agrees.balanced
#check APulso.Interference.Cosine.Profile.Agrees.work
#check APulso.Interference.Cosine.Profile.Agrees.rates
#check APulso.Interference.Cosine.Profile.Agrees.gain_rate

-- §1.17.4. Turn just the outer two rows
#check APulso.Interference.Cosine.InWind.only_left
#check APulso.Interference.Cosine.Profile.Agrees.opening
#check APulso.Interference.Cosine.Profile.Agrees.quiet
#check APulso.Interference.Cosine.Profile.core_second
#check APulso.Interference.Cosine.Profile.outer_pair
#check APulso.Interference.Cosine.Profile.edit_norm

-- §1.17.5. What the recipient cannot see
#check APulso.Slice.Chain.paired
#check APulso.Slice.Chain.control
#check APulso.Slice.Chain.warning
#check APulso.Slice.Chain.zero_centre
#check APulso.Interference.Cosine.same_centre
#check APulso.Interference.Cosine.Profile.edit_film

-- §1.17.6. Change just the next derivative
#check APulso.Slice.Chain.layer_rate
#check APulso.Interference.Cosine.Profile.order_rate
#check APulso.Interference.Cosine.Profile.reads_effect
#check APulso.Interference.Cosine.Profile.lower_orders
#check APulso.Interference.Cosine.Profile.next_order
#check APulso.Interference.Cosine.Profile.edit_bound
#check APulso.Interference.Cosine.Profile.correction_add
#check APulso.Interference.Cosine.Profile.price

-- §1.17.7. Hold every initial magnitude fixed
#check APulso.Interference.Cosine.Profile.prescribe
#check APulso.Interference.Cosine.Profile.arc_cont
#check APulso.Interference.Cosine.Profile.vary_norm
#check APulso.Interference.Cosine.Profile.vary_order
#check APulso.Slice.positive_ladder
#check APulso.Interference.Cosine.Profile.decision
#check APulso.Interference.Cosine.Profile.fixed_centre

-- §1.17.8. The cost of choosing a sign
#check APulso.Interference.Cosine.Profile.scale_order
#check APulso.Interference.Cosine.Profile.vary_size
#check APulso.Interference.Cosine.Profile.small

-- §1.17.9. Can one donor keep changing sides?
#check APulso.Interference.Cosine.Profile.Ready
#check APulso.Interference.Cosine.Profile.prepare
#check APulso.Interference.Cosine.Profile.Margins
#check APulso.Interference.Cosine.Profile.initial_window
#check APulso.Interference.Cosine.Profile.Close
#check APulso.Interference.Cosine.Profile.Record
#check APulso.Interference.Cosine.Profile.common_dates

-- §1.17.10. Choose the last date first
#check APulso.Interference.Cosine.Profile.Ready.adjust_order
#check APulso.Interference.Cosine.Profile.Ready.adjust_norm
#check APulso.Slice.Chain.zero_rows
#check APulso.Interference.Cosine.Profile.edit_path
#check APulso.Interference.Cosine.Profile.edit_gain
#check APulso.Interference.Cosine.InWind.work_at
#check APulso.Interference.Cosine.InWind.gap
#check APulso.Interference.Cosine.Profile.keep_margins
#check APulso.Interference.Cosine.Profile.keep_seen
#check APulso.Interference.Cosine.Profile.Ready.turn_one
#check APulso.Interference.Cosine.Profile.Ready.dates
#check APulso.Interference.Cosine.Profile.Record.answer

-- §1.17.11. What must change when help is lost?
#check APulso.Brocot.last_level
#check APulso.Brocot.loss_of_help
#check APulso.Interference.Cosine.Profile.Record.between

-- §1.18.1. What would a third coast have to do?
#check APulso.Interference.Cosine.Recipient
#check APulso.Interference.Cosine.Recipient.centre
#check APulso.Interference.Cosine.InWind.growth
#check APulso.Interference.Cosine.Profile.of_film
#check APulso.Interference.Cosine.Stock
#check APulso.Interference.Cosine.InWind.law
#check APulso.Interference.Cosine.InWind.left
#check APulso.Interference.Cosine.InWind.gap

-- §1.18.2. A slope that must fall
#check APulso.Interference.Cosine.Contact.Centre.budget
#check APulso.Interference.Cosine.Contact.Centre.orders
#check APulso.Interference.Cosine.Contact.price
#check APulso.Interference.Cosine.Contact.order_rate
#check APulso.Interference.Cosine.Contact.launch
#check APulso.Interference.Cosine.InWind.decision
#check APulso.Interference.Cosine.InWind.departure
#check APulso.Interference.Cosine.InWind.test_and_work
#check APulso.Interference.Cosine.InWind.donors

-- §1.18.3. Neither direction is excluded
#check APulso.Interference.Cosine.Profile.choice_rows
#check APulso.Interference.Cosine.Profile.choice_global
#check APulso.Interference.Cosine.Profile.choice_film
#check APulso.Interference.Cosine.Profile.choice_recipient
#check APulso.Interference.Cosine.Profile.choice_stock
#check APulso.Interference.Cosine.Profile.choice_work
#check APulso.Interference.Cosine.Profile.choice_gap
#check APulso.Interference.Cosine.Profile.choice_balanced
#check APulso.Interference.Cosine.Profile.choice_orders
#check APulso.Interference.Cosine.Profile.choice_second
#check APulso.Interference.Cosine.Profile.choice_opening
#check APulso.Interference.Cosine.Profile.choice_twins
#check APulso.Interference.Cosine.Profile.choice_near

-- §1.18.4. One interval for all the coasts
#check APulso.Interference.Cosine.Stock.single
#check APulso.Interference.Cosine.InWind.short_bound
#check APulso.Interference.Cosine.Contact.bound
#check APulso.Interference.Cosine.Contact.window
#check APulso.Interference.Cosine.Contact.falling
#check APulso.Interference.Cosine.Contact.no_recovery
#check APulso.Interference.Cosine.no_return

-- §1.18.5. Choose the crossing date
#check APulso.Interference.Cosine.Profile.edit_contact
#check APulso.Interference.Cosine.Profile.choice_return
#check APulso.Interference.Cosine.Profile.choose_date

-- §1.18.6. Two ways to escape the test
#check APulso.Interference.Cosine.Profile.delayed_same
#check APulso.Interference.Cosine.Profile.delayed_orders
#check APulso.Interference.Cosine.Profile.delayed_stock
#check APulso.Interference.Cosine.Profile.longer_film
#check APulso.Interference.Cosine.Profile.longer_rows
#check APulso.Interference.Cosine.Profile.longer_stock
#check APulso.Interference.Cosine.Profile.longer_orders

-- §1.18.7. Can another row always postpone the decision?
#check APulso.Interference.Cosine.InWind.threshold
#check APulso.Interference.Cosine.stock_closed
#check APulso.Interference.Cosine.stock_compact
#check APulso.Interference.Cosine.compact_alternative
#check APulso.Interference.Cosine.Contact.continuous_reading
#check APulso.Interference.Cosine.reading_alternative

-- §1.19.1. Count dates in a whole coast
#check APulso.Interference.Cosine.Reference
#check APulso.Interference.Cosine.history

-- §1.19.2. Continue the row computation
#check APulso.Interference.Cosine.ComplexCoast.term
#check APulso.Interference.Cosine.ComplexCoast.entire
#check APulso.Interference.Cosine.ComplexCoast.term_bound
#check APulso.Interference.Cosine.ComplexCoast.bound
#check APulso.Interference.Cosine.ComplexCoast.chain
#check APulso.Interference.Cosine.ComplexCoast.matches_chain
#check APulso.Interference.Cosine.InWind.trace_path
#check APulso.Interference.Cosine.InWind.effect_path

-- §1.19.3. Put a complex clock on a real reading
#check APulso.Interference.Cosine.ComplexCoast.signal_real
#check APulso.Interference.Cosine.ComplexCoast.signal_holo
#check APulso.Interference.Cosine.ComplexCoast.signal_bound
#check APulso.Interference.Cosine.ComplexCoast.row_joint
#check APulso.Interference.Cosine.ComplexCoast.order_joint

-- §1.19.4. How far can a derivative reach?
#check APulso.Interference.Cosine.Contact.layer_step
#check APulso.Interference.Cosine.Contact.order_rate
#check APulso.Interference.Cosine.Contact.growth

-- §1.19.5. Turn launch into a question at infinity
#check APulso.Interference.Cosine.Contact.down
#check APulso.Interference.Cosine.Contact.inverse_decay

-- §1.19.6. No first motion after infinite-order silence
#check APulso.LateSign.HalfPlaneTail.zero_of_flat
#check APulso.Interference.Cosine.ComplexCoast.analytic
#check APulso.Interference.Cosine.ComplexCoast.silence
#check APulso.Interference.Cosine.InWind.flat_silence
#check APulso.Interference.Cosine.InWind.launch_silence

-- §1.19.7. From one coast to a family
#check APulso.uniform_zero_count
#check APulso.Interference.Cosine.ComplexCoast.window

-- §1.19.8. Bound all rows after removing the common decay
#check APulso.Interference.Cosine.Contact.scaled_rate
#check APulso.Interference.Cosine.Contact.scaled_envelope
#check APulso.Interference.Cosine.Contact.scaled_bound
#check APulso.Interference.Cosine.ComplexCoast.scaled_box

-- §1.19.9. One reading of the recipient
#check APulso.Interference.Cosine.Contact.variation
#check APulso.Interference.Cosine.Contact.compare_power
#check APulso.Interference.Cosine.ComplexCoast.one_reading
#check APulso.Interference.Cosine.InWind.from_reading
#check APulso.Interference.Cosine.ComplexCoast.compact_family
#check APulso.Interference.Cosine.ComplexCoast.central_limit
#check APulso.Interference.Cosine.ComplexCoast.visible_iff
#check APulso.Interference.Cosine.ComplexCoast.late_reading
#check APulso.Interference.Cosine.ComplexCoast.reading_iff

-- §1.19.10. Why the marked effect must turn negative
#check APulso.Interference.Cosine.Contact.contact_allowance
#check APulso.Interference.Cosine.ComplexCoast.after_deadline
#check APulso.Interference.Cosine.ComplexCoast.decisions

-- §1.19.11. What the five rows retain
#check APulso.Interference.Cosine.Contact.Core.lower
#check APulso.Interference.Cosine.Contact.late_contact_uniform

-- §1.19.12. How much history did we use?
#check APulso.Interference.Cosine.ComplexCoast.real_row
#check APulso.Interference.Cosine.InWind.from_reference
#check APulso.Interference.Cosine.history
#check APulso.Interference.Cosine.Contact.rescaled_hit
#check APulso.Interference.Cosine.InWind.rescaled_zero
#check APulso.Interference.Cosine.InWind.rescaled_rate
#check APulso.Interference.Cosine.rescaled_history

-- §1.19.13. Keep the stock and let the recipient shrink
#check APulso.Interference.Cosine.Profile.combine_row
#check APulso.Interference.Cosine.Profile.scale_row
#check APulso.Interference.Cosine.Profile.scale_effect
#check APulso.Interference.Cosine.Profile.scale_work
#check APulso.Interference.Cosine.Profile.small_signs

-- §1.19.14. Can a moving recipient have zero limit?
#check APulso.Interference.Cosine.Profile.centre_limit
#check APulso.Interference.Cosine.Profile.edit_film
#check APulso.Interference.Cosine.Profile.moving_zero_limit

-- §1.19.15. Five observations on three launch rows
#check APulso.Interference.Cosine.Profile.ThreeRows.represent
#check APulso.Interference.Cosine.Profile.ThreeRows.first_four
#check APulso.Interference.Cosine.Profile.ThreeRows.four
#check APulso.Interference.Cosine.Profile.ThreeRows.recover

-- §1.19.16. When the first four readings vanish
#check APulso.Interference.Cosine.Profile.ThreeRows.identity
#check APulso.Interference.Cosine.Profile.ThreeRows.uniform
#check APulso.Interference.Cosine.Profile.ThreeRows.silent_centre
#check APulso.Interference.Cosine.Profile.ThreeRows.detects
#check APulso.Interference.Cosine.Profile.ThreeRows.sharp

-- §1.19.17. How large could the centre have been?
#check APulso.Interference.Cosine.Profile.ThreeRows.area_eq
#check APulso.Interference.Cosine.Profile.ThreeRows.four_iff
#check APulso.Interference.Cosine.Profile.ThreeRows.minimum
#check APulso.Interference.Cosine.Profile.ThreeRows.on_line
#check APulso.Interference.Cosine.Profile.ThreeRows.three_fail
#check APulso.Interference.Cosine.Profile.ThreeRows.larger

-- §1.19.18. The table supplied by one launch
#check APulso.Interference.Cosine.Profile.Products.realize
#check APulso.Interference.Cosine.Profile.Products.gram_coords
#check APulso.Interference.Cosine.Profile.Products.symmetric
#check APulso.Interference.Cosine.Profile.Products.layer
#check APulso.Interference.Cosine.Profile.Products.pair_eq
#check APulso.Interference.Cosine.Profile.Products.measure_table

-- §1.19.19. Test the difference of two explanations
#check APulso.Interference.Cosine.Profile.Products.ambiguous_iff
#check APulso.Interference.Cosine.Profile.Products.small_diff
#check APulso.Interference.Cosine.Profile.Products.Separates
#check APulso.Interference.Cosine.Profile.Products.recover
#check APulso.Interference.Cosine.Profile.Products.seen_norm
#check APulso.Interference.Cosine.Profile.Products.stable

-- §1.19.20. Can the same opening have two continuations?
#check APulso.Interference.Cosine.Profile.Products.history
#check APulso.Interference.Cosine.Profile.Products.future
#check APulso.Interference.Cosine.Profile.Products.three_history

-- §1.19.21. Compare an empty centre with a unit centre
#check APulso.Interference.Cosine.Profile.Products.actual
#check APulso.Interference.Cosine.Profile.Products.mix
#check APulso.Interference.Cosine.Profile.Products.mix_distance
#check APulso.Interference.Cosine.Profile.Products.extinguish
#check APulso.Interference.Cosine.Profile.Products.gap
#check APulso.Interference.Cosine.Profile.Products.zero_iff_square
#check APulso.Interference.Cosine.Profile.Products.zero_bound_iff
#check APulso.Interference.Cosine.Profile.Products.normalize
#check APulso.Interference.Cosine.Profile.Products.unit_witness
#check APulso.Interference.Cosine.Profile.Products.unit_bound_iff
#check APulso.Interference.Cosine.Profile.Products.centre_bound_iff

-- §1.19.22. What can a zero tell us without a bound?
#check APulso.Interference.Cosine.Profile.Products.Detects
#check APulso.Interference.Cosine.Profile.Products.Detects.alternative
#check APulso.Interference.Cosine.Profile.Products.AbsenceTest
#check APulso.Interference.Cosine.Profile.Products.absence_iff
#check APulso.Interference.Cosine.Profile.Products.test_profiles

-- §1.19.23. Read one component from the difference
#check APulso.Interference.Cosine.Profile.Products.unit_first_row
#check APulso.Interference.Cosine.Profile.Products.UnitDifference
#check APulso.Interference.Cosine.Profile.Products.unit_iff
#check APulso.Interference.Cosine.Profile.Products.unit_small
#check APulso.Interference.Cosine.Profile.Products.centre_ambiguity_iff
#check APulso.Interference.Cosine.Profile.Products.unit_test_iff
#check APulso.Interference.Cosine.Profile.Products.unitDirections
#check APulso.Interference.Cosine.Profile.Products.compact_directions
#check APulso.Interference.Cosine.Profile.Products.directions_iff

-- §1.19.24. Why count in eights?
#check APulso.Interference.Cosine.Profile.Products.rebuild
#check APulso.Interference.Cosine.Profile.Products.four_unique
#check APulso.Interference.Cosine.Profile.Products.kept_unique
#check APulso.Interference.Cosine.Profile.Products.kept_count

-- §1.19.25. Fill in the missing square
-- The elimination when s is positive is by hand.
#check APulso.Interference.Cosine.Profile.Products.SignedSquares
#check APulso.Interference.Cosine.Profile.Products.SignedSquares.symmetric
#check APulso.Interference.Cosine.Profile.Products.SignedSquares.restrict
#check APulso.Interference.Cosine.Profile.Products.completion_iff
#check APulso.Interference.Cosine.Profile.Products.SignedSquares.congr
#check APulso.Interference.Cosine.Profile.Products.signedSquares_iff_inertia
#check APulso.Interference.Cosine.Profile.Products.completion_inertia_iff
#check APulso.Interference.Cosine.Profile.Products.firstBlock
#check APulso.Interference.Cosine.Profile.Products.firstBlock_squares
#check APulso.Interference.Cosine.Profile.Products.no_extra_rank_iff

-- §1.19.26. How can a difference disappear in the limit?
-- The general closure argument is by hand.
#check APulso.Interference.Cosine.Profile.Products.normalized_difference
#check APulso.Interference.Cosine.Profile.Products.UnitDifference.null_rows
#check APulso.Interference.Cosine.Profile.Products.approaching
#check APulso.Interference.Cosine.Profile.Products.approaching_unit
#check APulso.Interference.Cosine.Profile.Products.approaching_limit
#check APulso.Interference.Cosine.Profile.Products.limit_unattainable
#check APulso.Interference.Cosine.Profile.Products.limit_direction

-- §1.19.27. Recover the whole table and lose a square root
#check APulso.Interference.Cosine.Profile.Products.omitLimit
#check APulso.Interference.Cosine.Profile.Products.omitLimit_exact
#check APulso.Interference.Cosine.Profile.Products.omitLimit_unstable
#check APulso.Interference.Cosine.Profile.Products.omitLimit_family
#check APulso.Interference.Cosine.Profile.Products.omitLimit_sharp
#check APulso.Interference.Cosine.Profile.Products.omitLimit_not_lipschitz
#check APulso.Interference.Cosine.Profile.Products.omitLimit_centre_sq
#check APulso.Interference.Cosine.Profile.Products.omitLimit_holder

-- §1.19.28. Count without an invertible square
#check APulso.Interference.Cosine.Profile.Products.small_iff_rank
#check APulso.Interference.Cosine.Profile.Products.four_plane
#check APulso.Interference.Cosine.Profile.Products.leftCol
#check APulso.Interference.Cosine.Profile.Products.plane_rows
#check APulso.Interference.Cosine.Profile.Products.plane_blocks
#check APulso.Interference.Cosine.Profile.Products.four_chart
#check APulso.Interference.Cosine.Profile.Products.ChartEntry
#check APulso.Interference.Cosine.Profile.Products.chart_count
#check APulso.Interference.Cosine.Profile.Products.chartTable
#check APulso.Interference.Cosine.Profile.Products.continuous_chartTable
#check APulso.Interference.Cosine.Profile.Products.chart_iff

-- §1.19.29. How many readings must we spend?
-- The example without an invertible square for the first 4m readings is by hand.
#check APulso.Interference.Cosine.Profile.Products.outer
#check APulso.Interference.Cosine.Profile.Products.reflected
#check APulso.Interference.Cosine.Profile.Products.late_pair
#check APulso.Interference.Cosine.Profile.Products.late_test
#check APulso.Interference.Cosine.Profile.Products.cross_zero
#check APulso.Interference.Cosine.Profile.Products.delayed_difference
#check APulso.Interference.Cosine.Profile.Products.necessary

-- §1.19.30. Which way do the readings part?
#check APulso.Interference.Cosine.Profile.Products.extend_record
#check APulso.Interference.Cosine.Profile.Products.DecidesCentre
#check APulso.Interference.Cosine.Profile.Products.decides_next_iff
#check APulso.Interference.Cosine.Profile.Products.no_crossing
#check APulso.Interference.Cosine.Profile.Products.next_norm
#check APulso.Interference.Cosine.Profile.Products.last_gap
#check APulso.Interference.Cosine.Profile.Products.stable_next_iff

-- §1.19.31. How many tables fit one record?
#check APulso.Interference.Cosine.Profile.Products.gram_centre
#check APulso.Interference.Cosine.Profile.Products.gram_difference
#check APulso.Interference.Cosine.Profile.Products.Invisible
#check APulso.Interference.Cosine.Profile.Products.invisible_diff
#check APulso.Interference.Cosine.Profile.Products.WithCentre
#check APulso.Interference.Cosine.Profile.Products.recover_with_centre
#check APulso.Interference.Cosine.Profile.Products.stable_extra
#check APulso.Interference.Cosine.Profile.Products.stable_with_centre
#check APulso.Interference.Cosine.Profile.Products.AtMostTwo
#check APulso.Interference.Cosine.Profile.Products.same_alternative
#check APulso.Interference.Cosine.Profile.Products.fixed_difference

-- §1.19.32. What a third table would require
#check APulso.Interference.Cosine.Profile.Products.Slice
#check APulso.Interference.Cosine.Profile.Products.NoThree
#check APulso.Interference.Cosine.Profile.Products.FullFour
#check APulso.Interference.Cosine.Profile.Products.in_slice
#check APulso.Interference.Cosine.Profile.Products.same_line
#check APulso.Interference.Cosine.Profile.Products.BelowFour
#check APulso.Interference.Cosine.Profile.Products.belowFour_of_line
#check APulso.Interference.Cosine.Profile.Products.at_most_two

-- §1.19.33. A cycle that rules out a line
#check APulso.Interference.Cosine.Profile.Products.no_three_of_embedding
#check APulso.Incidence.common_minor_line_bound
#check APulso.Incidence.ShareLine
#check APulso.Incidence.cycle_closed
#check APulso.Incidence.eq_of_coprime
#check APulso.Incidence.no_shared_line

-- §1.19.34. How to count a whole orbit
#check APulso.Incidence.independent_evaluations
#check APulso.Incidence.sumMask
#check APulso.Incidence.sublist_bit
#check APulso.Incidence.CommonSize
#check APulso.Incidence.orbitLengths
#check APulso.Incidence.orbit_mask
#check APulso.Incidence.orbit_size
#check APulso.Incidence.one_orbit
#check APulso.Incidence.orbit_spans
#check APulso.Incidence.others43_indivisible
#check APulso.Incidence.coprime43

-- §1.19.35. Which extra readings fail?
#check APulso.Interference.Cosine.Profile.Products.bad_extra_iff
#check APulso.Interference.Cosine.Profile.Products.unit_in_slice
#check APulso.Interference.Cosine.Profile.Products.same_probe_zeros
#check APulso.Interference.Cosine.Profile.Products.stable_of_slice
#check APulso.Interference.Cosine.Profile.Products.bracket_reading

-- §1.19.36. Can two comparisons identify a direction?
#check APulso.Interference.Cosine.Profile.Products.same_direction_of_ratio
#check APulso.Incidence.nonzero_everywhere
#check APulso.Incidence.coordinate_fibre_dvd
#check APulso.Incidence.constant_or_injective
#check APulso.Incidence.class_size
#check APulso.Incidence.coordinate_injective
#check APulso.Incidence.ratio_injective

-- §1.19.37. Does a direction locate the pair?
#check APulso.Interference.Cosine.Profile.Products.InFourSpace
#check APulso.Interference.Cosine.Profile.Products.pair_factors
#check APulso.Interference.Cosine.Profile.Products.transport_four
#check APulso.Interference.Cosine.Profile.Products.endpoint_in_four
#check APulso.Interference.Cosine.Profile.Products.common_four
#check APulso.Interference.Cosine.Profile.Products.ComplexFullFour
#check APulso.Interference.Cosine.Profile.Products.ComplexFullFour.real
#check APulso.Interference.Cosine.Profile.Products.ComplexFullFour.unique
#check APulso.Interference.Cosine.Profile.Products.placed_endpoint
#check APulso.Interference.Cosine.Profile.Products.pair_placement

-- §1.19.38. Could this table come from a launch?
#check APulso.Interference.Cosine.Profile.Products.Compatible
#check APulso.Interference.Cosine.Profile.Products.compatible_gram
#check APulso.Interference.Cosine.Profile.Products.gram_of_compatible
#check APulso.Interference.Cosine.Profile.Products.LaunchTable
#check APulso.Interference.Cosine.Profile.Products.launchTable_iff

-- §1.19.39. Three in a line give a whole interval
#check APulso.Interference.Cosine.Profile.Products.BelowThree
#check APulso.Interference.Cosine.Profile.Products.belowThree_of_line
#check APulso.Interference.Cosine.Profile.Products.belowThree_affine
#check APulso.Interference.Cosine.Profile.Products.segment_on_record
#check APulso.Interference.Cosine.Profile.Products.two_rows
#check APulso.Interference.Cosine.Profile.Products.gram_segment
#check APulso.Interference.Cosine.Profile.Products.straight_iff

-- §1.19.40. Do two comparisons share a launch?
#check APulso.Interference.Cosine.Profile.Products.cornerTable_gram
#check APulso.Interference.Cosine.Profile.Products.shared_corner
#check APulso.Interference.Cosine.Profile.Products.commonTable
#check APulso.Interference.Cosine.Profile.Products.recover_common
#check APulso.Interference.Cosine.Profile.Products.common_iff
#check APulso.Interference.Cosine.Profile.Products.no_reverse

-- §1.19.41. Moving all three tables together
#check APulso.Interference.Cosine.Profile.Products.Triangle.rival_iff
#check APulso.Interference.Cosine.Profile.Products.Triangle.exists_rival_iff
#check APulso.Interference.Cosine.Profile.Products.Triangle.Rival.lift

-- §1.19.42. What if we compare them forever?
#check APulso.Interference.Cosine.Profile.Products.Triangle.exchange_gram
#check APulso.Interference.Cosine.Profile.Products.Triangle.exchange_centre
#check APulso.Interference.Cosine.Profile.Products.Triangle.exchange_readings
#check APulso.Interference.Cosine.Profile.Products.history_difference
#check APulso.Interference.Cosine.Profile.Products.contact_difference

-- §1.19.43. One kick for every launch
#check APulso.Interference.Cosine.Profile.Products.KickFamily.same_increment
#check APulso.Interference.Cosine.Profile.Products.commonKick_iff
#check APulso.Interference.Cosine.Profile.Products.cross_iff_residual
#check APulso.Interference.Cosine.Profile.Products.cross_iff_turn
#check APulso.Interference.Cosine.Profile.Products.CompareOn.records
#check APulso.Interference.Cosine.Profile.Products.cross_of_readings
#check APulso.Interference.Cosine.Profile.Products.compareOn_iff

-- §1.19.44. How much absolute history must we keep?
#check APulso.Interference.Cosine.Profile.Products.KickFamily.shift
#check APulso.Interference.Cosine.Profile.Products.KickFamily.pairwise
#check APulso.Interference.Cosine.Profile.Products.KickFamily.squares
#check APulso.Interference.Cosine.Profile.Products.KickFamily.distinct
#check APulso.Interference.Cosine.Profile.Products.KickFamily.witness
#check APulso.Interference.Cosine.Profile.Products.KickFamily.coast_witness

-- §1.19.45. One record for all six launches
#check APulso.Interference.Cosine.Profile.Products.measure_kick_zero
#check APulso.Interference.Cosine.Profile.Products.shared_kick

-- §1.19.46. Let another wave participate
#check APulso.Crosswind.state
#check APulso.Crosswind.same_kick
#check APulso.Crosswind.global
#check APulso.Crosswind.vertical
#check APulso.Crosswind.coast_add
#check APulso.Crosswind.single_wind
#check APulso.Crosswind.part
#check APulso.Crosswind.comparison

-- §1.19.47. Which phase discloses the kick?
#check APulso.Crosswind.field
#check APulso.Crosswind.first_rate
#check APulso.Crosswind.start
#check APulso.Crosswind.opening
#check APulso.Crosswind.separates
#check APulso.Crosswind.sine_change
#check APulso.Crosswind.generated

-- §1.19.48. Why the comparison stays silent
#check APulso.FourierFlip.coast
#check APulso.Crosswind.real_axis
#check APulso.Crosswind.imag_axis
#check APulso.Crosswind.split_effect
#check APulso.Crosswind.hidden
#check APulso.Crosswind.private_iff

-- §1.19.49. When is a common change private?
#check APulso.Crosswind.Family.global
#check APulso.Crosswind.Family.increment
#check APulso.Crosswind.Family.coast_add
#check APulso.Crosswind.Family.part
#check APulso.Crosswind.Family.mixed
#check APulso.Crosswind.Family.change
#check APulso.Crosswind.Family.work_iff
#check APulso.Crosswind.Family.split_effect

-- §1.19.50. Leave the revealing wave out
#check APulso.Crosswind.Relay.launch
#check APulso.Crosswind.Relay.same_kick
#check APulso.Crosswind.Relay.vacant
#check APulso.Crosswind.Relay.created
#check APulso.Crosswind.Relay.receiver
#check APulso.Crosswind.Relay.neighbour
#check APulso.Crosswind.Relay.wind
#check APulso.Crosswind.Relay.initial_value
#check APulso.Crosswind.Relay.initial_rate
#check APulso.Crosswind.Relay.work
#check APulso.Crosswind.Relay.start
#check APulso.Crosswind.Relay.flat

-- §1.19.51. Account for the moving recipient
#check APulso.Trip.acceleration
#check APulso.Trip.acceleration_right
#check APulso.Crosswind.Relay.branch_eq
#check APulso.Crosswind.Relay.transporting_eq
#check APulso.Crosswind.Relay.transported_eq
#check APulso.Crosswind.Relay.acceleration_eq
#check APulso.Crosswind.marked_second
#check APulso.Crosswind.Relay.initial_second
#check APulso.Crosswind.Relay.isolate

-- §1.19.52. Read the sign in the new wave
#check APulso.Crosswind.Relay.second
#check APulso.Crosswind.Relay.second_from_row
#check APulso.Crosswind.opening_sign
#check APulso.Crosswind.Relay.separates
#check APulso.Crosswind.Relay.symmetries
#check APulso.Crosswind.Relay.split
#check APulso.Crosswind.Relay.hidden
#check APulso.Crosswind.Relay.private_iff
#check APulso.Crosswind.Relay.signal_rate
#check APulso.Crosswind.Relay.silent_signal
#check APulso.Crosswind.Relay.visible_sign
#check APulso.Crosswind.Relay.same_privacy
#check APulso.Crosswind.Relay.active_hidden

-- §1.19.53. What can change with the date?
#check APulso.Crosswind.Relay.axes
#check APulso.Crosswind.Relay.coast_translate
#check APulso.Crosswind.Relay.marked_translate
#check APulso.Crosswind.Relay.translated
#check APulso.Crosswind.Relay.rotate
#check APulso.Crosswind.Relay.gap
#check APulso.Crosswind.Relay.phase_law
#check APulso.Crosswind.Relay.private_at
#check APulso.Crosswind.Relay.radial
#check APulso.Crosswind.Relay.kick_at_meeting
#check APulso.Crosswind.Relay.signal_law
#check APulso.Crosswind.Relay.joint_law

-- §1.19.54. If the wave grows, do the readings move apart?
#check APulso.Crosswind.Balance.family
#check APulso.Crosswind.Balance.common
#check APulso.Crosswind.Balance.same_kick
#check APulso.Crosswind.Balance.work
#check APulso.Crosswind.Balance.orientations
#check APulso.Crosswind.Balance.signal_eq
#check APulso.Crosswind.Balance.signal_rate
#check APulso.Crosswind.Balance.wind
#check APulso.Crosswind.Balance.recipient
#check APulso.Crosswind.Balance.neighbour
#check APulso.Crosswind.Balance.carried
#check APulso.Crosswind.Balance.reading
#check APulso.Crosswind.Balance.reading_rate
#check APulso.Crosswind.Balance.first
#check APulso.Crosswind.Balance.prescribe

-- §1.20.1. Reverse the middle row
#check APulso.Interference.MiddleSign.global
#check APulso.Interference.MiddleSign.same_size
#check APulso.Interference.MiddleSign.gains
#check APulso.Interference.MiddleSign.middle_rate
#check APulso.Interference.MiddleSign.totals
#check APulso.Interference.MiddleSign.slope

-- §1.20.2. Measure the effect of one deletion
#check APulso.Interference.MiddleSign.middle
#check APulso.Brocot.redistribution
#check APulso.Brocot.redistribution_removal
#check APulso.Brocot.redistribution_continuousOn

-- §1.20.3. Sum the separate experiments
#check APulso.Brocot.weightedEffect_list
#check APulso.Brocot.weightedEffect_summable
#check APulso.Brocot.redistribution_eq
#check APulso.Brocot.redistribution_sum

-- §1.20.4. When must the squared frequencies be equally spaced?
#check APulso.Interference.Launch.edge_reverse
#check APulso.Interference.Launch.edge_moment
#check APulso.Interference.Launch.three_readings
#check APulso.Interference.Launch.spacing

-- §1.20.5. All the redistribution on shrinking rows
#check APulso.Interference.Separate.global
#check APulso.Interference.Separate.edges
#check APulso.Interference.Separate.readings
#check APulso.Interference.Separate.apart
#check APulso.Interference.Separate.totals
#check APulso.Interference.Separate.fast

-- §1.20.6. How much can a chosen set contribute?
#check APulso.Brocot.absoluteRedistribution_bound
#check APulso.Brocot.redistribution_price
#check APulso.Brocot.late_redistribution
#check APulso.Brocot.late_redistribution_list

-- §1.20.7. Choose the date away from every boundary
#check APulso.Brocot.InteriorZeros
#check APulso.Brocot.dense_interior_zeros
#check APulso.Brocot.late_interior_rise

-- §1.20.8. Which rows had to grow earlier?
#check APulso.Brocot.covered_amplitude
#check APulso.Brocot.positive_outside
#check APulso.Brocot.late_redistribution_history

-- §1.20.9. How small can the work be?
#check APulso.Brocot.QuietAfterGrowth
#check APulso.Brocot.QuietAfterGrowth.shrinks
#check APulso.Brocot.quietTotal_limit
#check APulso.Brocot.late_small_work
#check APulso.Brocot.QuietAfterGrowth.not_analytic

-- §1.20.10. Keep the whole history of one row
#check APulso.Interference.MiddleSign.wind_input
#check APulso.Interference.MiddleSign.wind_history
#check APulso.Interference.MiddleSign.wind_deletion
#check APulso.Interference.MiddleSign.wind_signs

-- §1.20.11. Bound the rows before choosing a restart
#check Toromi.LocalH3.bilinear_h2
#check Toromi.OpeningWeight.duhamel_from
#check APulso.TimeContinuation.coast_inputs

-- §1.20.12. Recover one derivative on a complex disc
#check APulso.TimeContinuation.quad_eq
#check APulso.TimeContinuation.step
#check APulso.TimeContinuation.coast_step
#check APulso.TimeContinuation.disc_bound
#check APulso.TimeContinuation.scaled_mem
#check APulso.TimeContinuation.ray_bound

-- §1.20.13. One summable bound for all the iterates
#check APulso.TimeContinuation.quad_bound
#check APulso.TimeContinuation.exists_majorant
#check APulso.TimeContinuation.step_bound

-- §1.20.14. Integrate from the edge of the disc
#check APulso.TimeContinuation.quad_continuous
#check APulso.TimeContinuation.quad_analytic
#check APulso.TimeContinuation.step_integrable
#check APulso.TimeContinuation.step_analytic

-- §1.20.15. Identify the motion on the real diameter
#check APulso.TimeContinuation.quad_diff
#check APulso.TimeContinuation.picard
#check APulso.TimeContinuation.picard_tendsto
#check APulso.TimeContinuation.continuation
#check APulso.Brocot.coefficient_analytic

-- §1.20.16. When one zero gives the whole history
#check APulso.Brocot.amplitude_sq_analytic
#check APulso.Brocot.work_analytic
#check APulso.Brocot.finite_work_zeros
#check APulso.Brocot.countable_work_exceptions
#check APulso.Brocot.InteriorZeros.work_history
#check APulso.Brocot.no_quiet_after_growth

-- §1.20.17. Choose the tolerance before the list
#check APulso.Brocot.quiet_bound
#check APulso.Brocot.late_visible_work

-- §1.20.18. How recently did the same row do positive work?
#check APulso.Brocot.work_integral
#check APulso.Brocot.last_level
#check APulso.Brocot.work_on_tail

-- §1.20.19. Use the earlier slope or the earlier energy
#check APulso.Brocot.slowKeys
#check APulso.Brocot.low_sum
#check APulso.Brocot.high_sum
#check APulso.Brocot.slowKeys_budget

-- §1.20.20. How far back must we look?
-- Substitute the two proposed choices of m in the budget hypothesis.
#check APulso.Brocot.absoluteRedistribution_union
#check APulso.Brocot.late_recent_work

-- §1.21.1. Keep the date and move the switch
#check APulso.Release.impulse
#check APulso.Release.reading
#check APulso.Release.discount
#check APulso.Release.weight
#check APulso.Release.fresh_le

-- §1.21.2. Follow the separation alone
-- The force enters the first path. The mass in the mixed term is the second path's.
#check APulso.Release.increment
#check APulso.Release.stopped
#check APulso.Release.at_contact

-- §1.21.3. What must happen while both runs exist?
#check APulso.Release.action
#check APulso.Release.forced_of_gap
#check APulso.Release.suffix_missed
#check APulso.Release.crossing

-- §1.21.4. How much action must fit before the date?
#check APulso.Release.forced_of_price
#check APulso.Release.missed_price
#check APulso.Release.quartic
#check APulso.Release.action_by_horizon
#check APulso.Release.action_of_rate

-- §1.21.5. One release can settle arrival
#check APulso.Release.reached
#check APulso.Release.missed_zero
#check APulso.Release.reached_iff

-- §1.21.6. Move the switch along one motion
#check APulso.Release.remaining
#check APulso.Release.rise
#check APulso.Release.reading_pos
#check APulso.Release.reading_le_remaining
#check APulso.Release.sum_rise
#check APulso.Release.unbounded_rise

-- §1.21.7. Make two cuts before the date
#check APulso.Release.product_error
#check APulso.Release.cut
#check APulso.Release.cut_mul
#check APulso.Release.impulse_zero
#check APulso.Release.profile_mul

-- §1.21.8. Which shapes can persist?
#check APulso.Release.profile_shape
#check APulso.Release.reached_profile

-- §1.22.1. Subtract half a turn
-- The hypotheses on the two arcs hold at the comparison point.
-- Reality gives the conjugate line at negative K.
#check APulso.vertical_on
#check APulso.Agreement.overShear
#check APulso.Agreement.row_law
#check APulso.Agreement.odd_rates_iff
#check APulso.Agreement.odd_future_iff

-- §1.22.2. Go out along the even rows
#check APulso.Slice.wind_transport
#check APulso.Agreement.Rows
#check APulso.Agreement.Rows.rate_formula
#check APulso.Agreement.partial_sum
#check APulso.Agreement.recover
#check APulso.Agreement.Rows.compare

-- §1.22.3. What does one rate cost?
#check APulso.Agreement.commonSize
#check APulso.Agreement.firstSize
#check APulso.Agreement.plateau_transfer
#check APulso.Agreement.plateau_sizes
#check APulso.Agreement.price_iff
#check APulso.Agreement.price_harmonic
#check APulso.Agreement.price_log
#check APulso.Agreement.no_uniform_price

-- §1.22.4. Two divisions at one row
#check APulso.Agreement.translate_products
#check APulso.Agreement.Rows.window
#check APulso.Agreement.Window.transfer_rate
#check APulso.Agreement.Window.products
#check APulso.Agreement.Window.values

-- §1.22.5. An agreement that undoes itself
#check APulso.Agreement.MiddleLaw.zero_iff
#check APulso.Agreement.Window.second
#check APulso.Agreement.Window.tie
#check APulso.Agreement.Window.curvature
#check APulso.Agreement.Window.departure
#check APulso.Agreement.Rows.plateau_rates

-- §1.22.6. Can the agreement occur inside the motion?
-- The target fixes a finite projection and leaves higher rows unspecified.
#check APulso.Agreement.low_injective
#check APulso.Agreement.BasisRows
#check APulso.Agreement.basisRows
#check APulso.Agreement.step_basis
#check APulso.Agreement.prescribe_low
#check APulso.Agreement.interior_plateau
#check APulso.Agreement.Rows.realize
#check APulso.Agreement.coast_plateau

-- §1.22.7. How much does the second rate save?
-- Apply Rows.prices to the solution furnished by Rows.sub.
#check APulso.Agreement.Rows.sub
#check APulso.Agreement.Window.two_rates
#check APulso.Agreement.secondSize
#check APulso.Agreement.row_price
#check APulso.Agreement.two_rates
#check APulso.Agreement.Rows.prices

-- §1.22.8. Every odd row at every later date
#check APulso.OddPair.all_positive
#check APulso.Agreement.start_difference
#check APulso.Agreement.bare
#check APulso.Agreement.coast_positive
#check APulso.Agreement.all_odd

-- §1.22.9. Reverse just one common sign
-- The unforced arc supplies the difference of the rotated scalar rows.
-- The same vertical prescription realizes both on forced arcs.
#check APulso.Agreement.prescription_pos
#check APulso.Agreement.finite_law
#check APulso.Agreement.sign_change_exists
#check APulso.Agreement.SignChange.lt
#check APulso.Agreement.SignChange.negative
#check APulso.Agreement.Rows.realize_forced
#check APulso.Agreement.sharedForce_coefficients
#check APulso.Agreement.signedStart_row
#check APulso.Agreement.forced_pair
#check APulso.Agreement.halfDifference_apply
#check APulso.Agreement.force_invariant
#check APulso.Agreement.same_difference
#check APulso.Agreement.same_magnitudes
#check APulso.Agreement.six_card
#check APulso.Agreement.six_and_infinite

-- §1.23.1. What comes after the two equal rows?
-- The common input cancels. The remaining equations have d(t) = exp(-t)/4.
#check APulso.Agreement.Rows.sub
#check APulso.Agreement.jet
#check APulso.Agreement.reversed

-- §1.23.2. Each derivative fixes one more row
#check APulso.Agreement.delay_next
#check APulso.Agreement.delay_law
#check APulso.Agreement.delay_pos
#check APulso.Agreement.ratio_zero
#check APulso.Agreement.ratio_next
#check APulso.Agreement.ratio_product
#check APulso.Agreement.Triangular.leading
#check APulso.Agreement.Triangular.iff_zero
#check APulso.Agreement.Rows.delay_jet
#check APulso.Agreement.Rows.delay_jet_cont
#check APulso.Agreement.Rows.delay_iff
#check APulso.Agreement.Rows.delay_rate
#check APulso.Agreement.Rows.delay_exact
#check APulso.Agreement.right_sign

-- §1.23.3. How large are the required values?
#check APulso.OddPair.leading_zero
#check APulso.OddPair.growth
#check APulso.Agreement.delay_unbounded
#check APulso.Agreement.Rows.flat_iff
#check APulso.Agreement.Rows.first_sign
#check APulso.Agreement.Rows.zero_of_returns

-- §1.23.4. Which rates still fit?
#check APulso.Agreement.OnCoast
#check APulso.Agreement.prescribe_reversed
#check APulso.Agreement.coast_delay
#check APulso.Agreement.delay_cap_iff
#check APulso.Agreement.Rows.delay_floor
#check APulso.Agreement.coast_rate_iff
#check APulso.Agreement.coast_minimum

-- §1.23.5. Subtracting nearly equal terms
#check APulso.Agreement.central_factor
#check APulso.Agreement.response_change
#check APulso.Agreement.coast_change
#check APulso.Agreement.relative_change
#check APulso.Agreement.coast_cancel_iff

-- §1.23.6. Start at any positive row
-- In these declarations the target row is n+1. The lower values are indexed from 0 to n.
#check APulso.Agreement.prediction_congr
#check APulso.Agreement.prediction_first
#check APulso.Agreement.prediction_three
#check APulso.Agreement.Rows.predict_jet
#check APulso.Agreement.Rows.predict_jet_cont
#check APulso.Agreement.Rows.predict_iff
#check APulso.Agreement.Rows.predict_rate
#check APulso.Agreement.Rows.predict_exact
#check APulso.Agreement.coast_predict
#check APulso.Agreement.coast_departure

-- §1.23.7. Can the lower rows keep cancelling?
-- The rescaling and the recurrence for polynomial rows are worked out in the text.
#check APulso.Agreement.Diagonal.μ_eq_rate_sub
#check APulso.Agreement.Diagonal.leadingFactor_eq
#check APulso.OddPair.leading_pos

-- §1.23.8. A bound independent of the distance
-- The coefficient estimates here are for scalar polynomials.
#check APulso.Agreement.coefficientMass_add
#check APulso.Agreement.coefficientMass_mul
#check APulso.Agreement.coefficientMass_prod
#check APulso.Agreement.coefficientMass_taylor

-- §1.23.9. The determinant at zero
-- The constant term determinant and the finite Taylor bound are separate lemmas.
#check APulso.Agreement.Diagonal.G_succ
#check APulso.Agreement.Diagonal.stack_succ
#check APulso.Agreement.Diagonal.det_formula
#check APulso.Agreement.Diagonal.det_lower
#check APulso.Agreement.taylor_floor_of_radius

-- §1.23.10. Which rows can cancel together?
-- The passage to minors of the differentiated rows is a hand argument.

-- §1.23.11. A large value among neighboring predictions
-- The neighboring lower bound for general n is proved in the text. See §1.23.3 for n = 1.

-- §1.23.12. Can reversals accumulate?
-- The gap estimate holds for bounded shear. The compact zero count uses §1.23.11.
#check APulso.Agreement.Rows.gap_bound
#check APulso.Agreement.Rows.backward_zero
#check APulso.Agreement.Rows.backward_unique

-- §1.23.13. How many turns fit in a short interval?
-- The client checks the ordered alternating signs. The exact count uses Rolle in the text.
#check APulso.Agreement.OnCoast.add_scaled
#check APulso.Agreement.OnCoast.add_scaled_jet
#check APulso.Agreement.coast_turns

-- §1.24.1. Keep the two ends
#check APulso.Agreement.damped_square
#check APulso.Agreement.Window.symmetric_rate
#check APulso.Agreement.transfer_square
#check APulso.Agreement.middle_square
#check APulso.Agreement.products_square
#check APulso.Agreement.raw_products_square
#check APulso.Agreement.successive_squares

-- §1.24.2. Many returns on one interval
-- The height sum is formal. Rolle for the transfer zero and the cubic bound are in the text.
#check APulso.Agreement.two_leg_square
#check APulso.Agreement.return_area
#check APulso.Agreement.excursion_square
#check APulso.Agreement.sum_square_on_disjoint
#check APulso.Agreement.excursion_sum

-- §1.24.3. When does a count follow?
-- The compactness argument and the use of §1.23.11 at the left end are hand proofs.
#check APulso.Agreement.Rows.backward_unique

-- §1.24.4. Keep the low row and move the returns
-- For the local dependence and superposition. The small-data construction
-- and its mass estimate are given in the text.
#check APulso.Agreement.Rows.predict_rate
#check APulso.Agreement.OnCoast.add_scaled_jet

-- §1.24.5. Move both factors in three dimensions
#check APulso.FourierProducts.incoming_eq
#check APulso.FourierProducts.reversed
#check APulso.FourierProducts.incoming_rate
#check APulso.FourierProducts.weighted
#check APulso.FourierProducts.gap
#check APulso.FourierProducts.separate
#check APulso.FourierProducts.projected
#check APulso.FourierProducts.full_row
#check APulso.FourierProducts.perpendicular

-- §1.24.6. What remains at equal rates?
#check APulso.FourierProducts.same_rate
#check APulso.FourierProducts.transfer_square
#check APulso.FourierProducts.same_rate_square
#check APulso.FourierProducts.two_rates_square
#check APulso.EqualDecay.antisymmetric
#check APulso.EqualDecay.same_decay
#check APulso.EqualDecay.incoming_eq

-- §1.24.7. Does either term vanish?
-- Start any unforced shear arc with the stated odd data. Globality comes from §1.7.
#check APulso.EqualDecay.first_bound
#check APulso.EqualDecay.cancellation
-- The added sine and the resulting strict comparison near launch are a hand calculation.

-- §1.25.1. An allowance on every attained interval
#check APulso.Arc.energy_rate
#check APulso.Arc.energy_balance
#check APulso.Arc.slope_bound
#check APulso.Arc.slope_budget

-- §1.25.2. Look back one half-life of the product
#check APulso.HeatCredit.half
#check APulso.HeatCredit.carried
#check APulso.HeatCredit.carried_bound
#check APulso.HeatCredit.earlier_bound

-- §1.25.3. Omit different partners for each key
#check APulso.SparsePartners.partner_mass
#check APulso.SparsePartners.deleted_bound
#check APulso.SparsePartners.sphere_budget
#check APulso.SparsePartners.rate_budget

-- §1.25.4. One comparison for arrival
#check APulso.SparsePartners.cover
#check APulso.HeatCredit.charge
#check APulso.HeatCredit.integrated
#check APulso.HeatCredit.present_limit
#check APulso.HeatCredit.Budget
#check APulso.HeatCredit.Budget.action
#check APulso.HeatCredit.budget_of_arrival
#check APulso.HeatCredit.reached_iff

-- §1.25.5. Choose the rows before the omissions
#check APulso.HeatCredit.costly_of_miss

-- §1.25.6. One rate at each output can take almost everything
-- The separated blocks and the reduction modulo d_j are a hand construction.

-- §1.25.7. What has to be bounded along the motion?
#check APulso.PairDuhamel.tensor_norm
#check APulso.PairDuhamel.rate
#check APulso.PairDuhamel.duhamel

-- §1.25.8. A circle for each pair of heights
#check APulso.CircleWeights.shared_height

-- §1.25.9. How often can a circle use the same rows?
-- The text supplies the counts and the sixth powers from distinct triples.
-- circle_bound takes the resulting estimates as inputs.
#check APulso.CircleWeights.six_factors
#check APulso.CircleWeights.circle_bound

-- §1.25.10. Two different frequency scales
-- The cube partition and the plane incidence estimates are in the text.

-- §1.25.11. Use the selection at the later date
-- Lean checks the finite shell summation. The time integration and
-- construction of the majorant in (11) are a hand argument.
#check APulso.ShellOverlap.row_bound
#check APulso.ShellOverlap.column_bound
#check APulso.ShellOverlap.overlap

-- §1.25.12. Put the two orders back together
#check APulso.FourierProducts.combined_eq
#check APulso.FourierProducts.both_dot
#check APulso.FourierProducts.recover_both
#check APulso.FourierProducts.combined_ne_zero

-- §1.25.13. One finite set against all the lists
-- The implication uses an integrable majorant as in (11).
#check APulso.HeatCredit.account
#check APulso.HeatCredit.moving_bound
#check APulso.HeatCredit.one_set
#check APulso.HeatCredit.large_action
#check APulso.HeatCredit.moving_cost

-- §1.25.14. How much came directly from the force?
-- The single pair estimate is formal. The summed error is in the text.
#check APulso.PairDuhamel.force_error

-- §1.25.15. How small can a transporting factor be?
#check APulso.ThinPlane.cross_bound
#check APulso.ThinPlane.cofactor
#check APulso.ThinPlane.det_zero
-- The plane through all partners and the annulus count are in the text.

-- §1.25.16. How much of a pair survives projection?
#check APulso.FourierProducts.projected_dot
#check APulso.FourierProducts.factors_bound
#check APulso.FourierProducts.product_bound
-- The example testing the sixth power is a hand calculation.

-- §1.25.17. Compare the projected sums with their own past
#check APulso.ProjectedPrice.weighted
#check APulso.ProjectedPrice.weighted_cont
#check APulso.ProjectedPrice.price
#check APulso.ProjectedPrice.lower

-- §1.25.18. Can the weights alone exhaust the budget?
#check APulso.ProjectedPrice.price_le
-- The H⁵ summation and the two integrated estimates are hand proofs.

-- §1.25.19. What a missed horizon requires of the projected sums
#check APulso.ProjectedPrice.dominates
-- The text combines (11), the determinant and the finite estimates
-- to prove the projected criterion. The equivalence is not a Lean theorem.

-- §1.25.20. Does a whole rate survive?
-- The reflected pairs at one output are a hand example.

-- §1.26.1. Three requests for a cancellation
-- The text derives the ratios from the two Fourier rows.
#check APulso.Diameters.ratio
#check APulso.Diameters.three_columns

-- §1.26.2. A shortest pair
#check APulso.Diameters.occupied
#check APulso.Diameters.grouped
#check APulso.Diameters.mem_ends
#check APulso.Diameters.twice
#check APulso.Diameters.gap_eq
#check APulso.Diameters.rate_gap
#check APulso.Diameters.cross_sum
#check APulso.Diameters.shorter
#check APulso.Diameters.least

-- §1.26.3. Unequal lengths
#check APulso.FourierProducts.quiet_iff
#check APulso.FourierProducts.quiet_cross_matched
#check APulso.FourierProducts.quiet_cross
#check APulso.Diameters.same_sphere
#check APulso.Diameters.first_unequal

-- §1.26.4. Which velocity lines can be quiet together?
-- The 3D frame and its connection to the projection are in the text.
-- Lean checks the contraction after expansion in the chosen frame.
#check APulso.QuietCircle.contraction
#check APulso.QuietCircle.diameter
#check APulso.QuietCircle.turn_invertible

-- §1.26.5. Two routes across the circle
#check APulso.QuietCircle.two_routes
#check APulso.QuietCircle.separation
#check APulso.QuietCircle.signed_crosses

-- §1.26.6. The opposite key
-- The identification of the two paths as reflections is a hand proof.
#check APulso.QuietCircle.axis_dot
#check APulso.QuietCircle.axis_gram
#check APulso.QuietCircle.two_reflections
#check APulso.QuietCircle.circular_line
#check APulso.QuietCircle.circular_diameter
#check APulso.Diameters.exact_group

-- §1.26.7. What did the opposite key supply?
-- The four-key example and the rationality of the squared height ratio
-- are in the text. The coordinate obstruction is formal.
#check APulso.QuietCircle.opposite_active
#check APulso.QuietCircle.gram
#check APulso.QuietCircle.three_lines
#check APulso.QuietCircle.ratio_obstruction
#check APulso.QuietCircle.no_three

-- §1.26.8. Follow one cancellation
-- The unrestricted descent and equivalence use the hand geometry in
-- §§1.26.4–6. The descent from an unequal pair is proved in Lean.
#check APulso.Diameters.companion
#check APulso.Diameters.unequal_descent

-- §1.27.1. Keep the full vector at each output
#check APulso.Diameters.grouped_sum
#check APulso.OutputMass.gamma
#check APulso.OutputMass.gamma_cont
#check APulso.OutputMass.gamma_le
#check APulso.OutputMass.Budget

-- §1.27.2. What overlapping heat integrals cost
#check APulso.HeatOverlap.response
#check APulso.HeatOverlap.response_cont
#check APulso.HeatOverlap.response_rate
#check APulso.HeatOverlap.pair
#check APulso.HeatOverlap.overlap
#check APulso.HeatOverlap.square
#check APulso.TimeSize.triangle

-- §1.27.3. How much must survive on one prefix?
#check APulso.OutputMass.row
#check APulso.OutputMass.row_bound
#check APulso.OutputMass.mass_bound
#check APulso.OutputMass.finite_bound
#check APulso.OutputMass.allowance
#check APulso.OutputMass.one_set
#check APulso.OutputMass.budget_of_arrival
#check APulso.OutputMass.costly_of_miss
#check APulso.OutputMass.reached_iff

-- §1.27.4. How large can one rate be?
-- The proof of (21) is in the text. It uses (13)–(14) on translated
-- cubes and sums the two ranges of output sizes separately.

-- §1.27.5. One bound against all the choices
-- Lean checks the estimate with any continuous subtraction of bounded
-- time size. The application to the rate supremum uses the hand bound (21).
#check APulso.OutputMass.reserve
#check APulso.OutputMass.costly_excess
#check APulso.Diameters.retained

-- §1.27.6. Many rates at many outputs at once
#check APulso.Diameters.more
#check APulso.Diameters.many
-- The output count and simultaneous conclusion are in the text.

-- §1.27.7. Let the vectors cancel over time too
-- The text combines the row formula, (19) and (21) to compare
-- responses with rate choices depending on both dates.

-- §1.28.1. A cancellation at every output
-- The radial fields and the moment expansion (22) are in the text.

-- §1.28.2. The coefficient at rate three
#check APulso.SwirlPair.pair
#check APulso.SwirlPair.rate_three
#check APulso.HeatMoments.unique
#check APulso.HeatMoments.exists_nonzero
#check APulso.HeatMoments.grouped_nonzero
#check APulso.SwirlPair.responds
-- The two input coefficients are premises in Lean. Their derivation
-- from the circular state and the identification of (23) are in the text.

-- §1.28.3. Which derivatives belong to the coast?
-- Smooth inputs in physical coordinates give uniform Fourier bounds.
#check APulso.rapid_initial
#check APulso.physical_rows
-- Arrival supplies every spatial order. Then differentiate on the closed interval.
#check APulso.Arc.rapid_rows
#check APulso.Rows.raw
#check APulso.Arc.orders
#check APulso.Rows.joint
#check APulso.Arc.momentum
#check APulso.PeriodicPair
#check APulso.Arc.periodic_pair_of_smooth
#check APulso.PeriodicPair.arc
#check APulso.smooth_arrival_iff
#check APulso.observable_positive_iff_smooth_coast
-- The common order induction and the rough launch example are in the text.
-- For m = 1 in (24) these use the full sum over ordered inputs.
#check APulso.Brocot.inputRate_of_inputAt_eq_zero
#check APulso.Brocot.input_deriv

-- §1.28.4. A row with every derivative zero at release
-- The comparison with the actual coast is by hand.

-- §1.28.5. Give the release a smooth past
-- The cutoff construction is by hand.

-- §1.28.6. A finite test from one surviving rate
-- The strip and maximum principle estimates are in the text.

-- §1.28.7. Recover one coefficient to half its length
#check APulso.RateSpacing.gap_pos
#check APulso.RateSpacing.gap_le_sum
#check APulso.RateSpacing.gap_le_diff
#check APulso.RateSpacing.weight_bound
#check APulso.RateAverage.isolate
-- The text identifies the repeated integral with these weights.

-- §1.28.8. How long can the list of zeros be?
#check APulso.RateAverage.finite_order
#check APulso.RateAverage.repeated
-- Lean rules out a geometric upper bound at all orders for the weighted
-- sum under the stated error estimate. The explicit (26) is by hand.

-- §1.28.9. Where the coast supplies the bound
#check APulso.TimeContinuation.weighted_initial_bound
#check APulso.TimeContinuation.weighted_ray_bound
#check APulso.TimeContinuation.weighted_quad_bound
#check APulso.TimeContinuation.weighted_picard
#check APulso.TimeContinuation.weighted_envelope
#check APulso.RowSupremum.bound
#check APulso.RowSupremum.Bounds.select
#check APulso.TimeContinuation.weighted_restart
#check APulso.TimeContinuation.coast_exponential
#check APulso.RowSupremum.Example.continuous
#check APulso.RowSupremum.Example.tail
#check APulso.RowSupremum.Example.sup_sum_le
#check APulso.RowSupremum.Example.row_sup
#check APulso.RowSupremum.Example.not_summable_sup
#check APulso.TimeContinuation.no_coast_past
-- For the circular state, failure of every exponential weight is by hand.

-- §1.28.10. What survives truncation?
-- The dimension count and the uniform bound on compact intervals are by hand.
#check APulso.Brocot.inputRate_two
#check APulso.Brocot.coefficient_second_right
#check APulso.Brocot.two_inputs_deriv
-- The extra argument of §4.3 supplies the edge and active product by hand.
#check APulso.EmptyEdge.support
#check APulso.EmptyEdge.rate_gap
#check APulso.EmptyEdge.rate_lt
#check APulso.EmptyEdge.second_derivative

-- §1.28.11. Can this be the middle of a coast?
-- The reduction to the normal equation is by hand. The classification
-- for the further consequence in §4.3 is external.

-- §1.28.12. Which rows can appear first?
-- Identifying the derivatives with this recurrence is by hand.
#check APulso.EdgeIteration.step_monomial
#check APulso.EdgeIteration.step_factor
#check APulso.EdgeIteration.lifted_step

-- §1.28.13. Why follow the whole edge?
#check APulso.EdgeIteration.lifted_first
#check APulso.EdgeIteration.iter_eval
#check APulso.EdgeIteration.alternating_sum
#check APulso.EdgeIteration.factorial_bound
#check APulso.EdgeIteration.two_pow_bound
#check APulso.EdgeIteration.restored_bound

-- §1.28.14. What a past would cost
-- Supply the common complex disc, height and finite shifts by hand.
#check APulso.EdgeDisc.Control
#check APulso.EdgeDisc.row_of_equation
#check APulso.EdgeDisc.Control.bound_half
#check APulso.EdgeDisc.Control.taylor_bound
#check APulso.EdgeDisc.Control.no_geometric_lower
#check APulso.EdgeDisc.Control.no_edge

-- §1.29.1. Hold the output fixed
#check APulso.MirrorAddress.dot_mirror
#check APulso.MirrorAddress.area_mirror
#check APulso.MirrorAddress.sq_mirror
#check APulso.MirrorAddress.mirror_sub
-- The identification with the projected velocity in (27) is in the text.
-- The scalar coefficient is checked in §1.29.15.

-- §1.29.2. The only other split
#check APulso.MirrorAddress.ordered_split
#check APulso.MirrorAddress.integer_split
#check APulso.MirrorAddress.integral_iff
#check APulso.MirrorAddress.base_iff
#check APulso.MirrorAddress.all_integral
#check APulso.MirrorAddress.five_address

-- §1.29.3. How many sheets?
#check APulso.MirrorAddress.returns_iff
#check APulso.MirrorAddress.primitive_iff
#check APulso.MirrorAddress.order_pos
#check APulso.MirrorAddress.order_dvd
#check APulso.MirrorAddress.returns_order
#check APulso.MirrorAddress.address_pair
#check APulso.MirrorAddress.returns_partner
#check APulso.MirrorAddress.order_partner
#check APulso.MirrorAddress.period_iff
#check APulso.MirrorAddress.axial_periods
#check APulso.MirrorAddress.period_partner
#check APulso.MirrorAddress.period_representatives
#check APulso.MirrorAddress.five_order
#check APulso.MirrorAddress.five_period
#check APulso.MirrorAddress.five_cover

-- §1.29.4. Holding just the rate
-- The two distinct length splits and the dilation are in the text.

-- §1.29.5. Separate the products by their growth
-- The growth estimate and the simultaneous assertion in (28) are by hand.

-- §1.29.6. What the missing reflections require
#check APulso.SignMoments.of_powers
#check APulso.SignMoments.grouped
#check APulso.SignMoments.Vanishes.reweight
#check APulso.SignMoments.Vanishes.opposite
#check APulso.SignMoments.Vanishes.both_above

-- §1.29.7. One motion for all those outputs
-- The mild iteration in amplitude and the countable exclusions are by hand.

-- §1.29.8. Every represented rate loses a reflection
#check APulso.MirrorTrace.reduced
#check APulso.MirrorTrace.trace_integral_iff
#check APulso.MirrorTrace.recurrence
#check APulso.MirrorTrace.step_injective
#check APulso.MirrorTrace.trace_dot
#check APulso.MirrorTrace.card_le_exits
#check APulso.MirrorTrace.dvd_of_return
#check APulso.MirrorTrace.card_le_missing
-- The parity test and the restriction to outputs off the axes and diagonals are by hand.

-- §1.29.9. Can a circular profile evade one test?
-- The two smooth densities and the argument by interpolation are in the text.

-- §1.29.10. Can the signs keep using the same inputs?
#check APulso.SignMoments.Mixed.reweight
#check APulso.SignMoments.Mixed.grouped
-- Choosing the transverse weights and the common dilation is by hand.

-- §1.29.11. Put one disc on five sheets
#check APulso.MirrorAddress.five_rate
-- The period average is identified directly on the five sheets.

-- §1.29.12. The term the average must supply
#check APulso.SheetReturn.kept_row
#check APulso.SheetReturn.omitted_row
#check APulso.SheetReturn.opposite
#check APulso.SheetReturn.split
#check APulso.SheetReturn.at_rate
#check APulso.SheetReturn.residual
#check APulso.SheetReturn.equation

-- §1.29.13. Which rows may we keep?
#check APulso.SheetConverse.subgroup_part
#check APulso.SheetConverse.classification
#check APulso.SheetConverse.two_waves
#check APulso.SheetConverse.witness
#check APulso.SheetConverse.residual_iff
#check APulso.SheetConverse.at_rate_iff
#check APulso.SheetConverse.equation
#check APulso.SheetConverse.coast_iff

-- §1.29.14. Keep the next product in the actual equation
-- Rescaling, the expansion in amplitude and its remainder are by hand.

-- §1.29.15. Six ways to contribute below thirteen
#check APulso.CoverCubic.pair_eq
#check APulso.CoverCubic.pair_swap
#check APulso.CoverCubic.e_ge
#check APulso.CoverCubic.mem_low
#check APulso.CoverCubic.nonzero_mem
#check APulso.CoverCubic.low_pairs
#check APulso.CoverCubic.low_rate
#check APulso.CoverCubic.weights

-- §1.29.16. A nonzero cubic coefficient
#check APulso.CoverCubic.coefficient
#check APulso.CoverCubic.positive
-- The integral remainder and the bounds on the stream samples are in the text.

-- §1.29.17. The same average throughout a smooth past
-- The comparison of coasts, identical averaged pasts and their forcing is by hand.

-- §1.30.1. Translations that fix one output
#check APulso.CyclicSheets.mem_H
#check APulso.CyclicSheets.order_dvd
#check APulso.CyclicSheets.index_dvd
#check APulso.CyclicSheets.mem_parallel
#check APulso.CyclicSheets.phase_formula
#check APulso.CyclicSheets.parallel_le
#check APulso.CyclicSheets.k_mem
#check APulso.CyclicSheets.exact_below
#check APulso.CyclicSheets.eventually_off
#check APulso.CyclicSheets.off_size
-- The translation by a Bézout vector and separation of a finite list are by hand.

-- §1.30.2. When does every average follow the same equation?
#check APulso.CyclicSheets.minusOne_bound
#check APulso.CyclicSheets.minusOne_tendsto
#check APulso.ParallelRows.proportional
#check APulso.ParallelRows.transverse
#check APulso.ParallelRows.mixed
#check APulso.ParallelRows.silent
#check APulso.CyclicCoast.positive
#check APulso.CyclicCoast.distance
#check APulso.CyclicCoast.row_bound
#check APulso.CyclicCoast.eventually_positive
#check APulso.CyclicCoast.eventually_global
#check APulso.CyclicCoast.uniform
#check APulso.CyclicCoast.isolated
#check APulso.CyclicCoast.heat_sum
#check APulso.CyclicCoast.departs
#check APulso.CyclicCoast.separates
#check APulso.ProjectedCoast.shear
#check APulso.ProjectedCoast.positive
#check APulso.ProjectedCoast.retained
#check APulso.ProjectedCoast.error
#check APulso.ProjectedCoast.separates
-- The separation in Lean starts from a nonzero rate group. See §1.26.8
-- for the hand descent from an active pair. Quietness under deletion and
-- the general equivalence are argued in the paper.

-- §1.30.3. How much fits under one label?
#check APulso.ReturnLine.split
#check APulso.ReturnLine.compare
#check APulso.ReturnLine.bound
#check APulso.ReturnQuota.reciprocal_sum
#check APulso.ReturnQuota.weighted_sum
#check APulso.ReturnQuota.local_bound

-- §1.30.4. Several outputs at the same date
#check APulso.ReturnQuota.at_output
#check APulso.ReturnQuota.series
#check APulso.ReturnQuota.cost_sq
#check APulso.ReturnQuota.joint
-- Count at most two representatives per opposite pair. The passage
-- to growing allowances and the shell sum are by hand.

-- §1.30.5. The logarithm supplied by the forced motion
#check APulso.OutputMass.finite_bound
#check APulso.OutputMass.reached_iff
-- The exhaustion, H³ bound, Grönwall estimate and (33) are by hand.

-- §1.30.6. How much of the cost can we divide away?
#check APulso.OutputGauge.Gauge.primitive_mono
#check APulso.OutputGauge.Gauge.estimate
#check APulso.OutputGauge.Gauge.bounded
-- Lean assumes an upper bound of the form (33) and an unbounded primitive.

-- §1.30.7. Allow whole lists of returns to be discarded
#check APulso.OutputGauge.Gauge.after_removal
-- The cutoff argument, (35)–(36) and the application are by hand.

-- §1.30.8. What must act together on a missed horizon?
-- The choice of simultaneous outputs and interval is in the paper.

-- §1.30.9. One finite cycle per output
-- The uniform finite truncation and choice of translations are by hand.

-- §1.31.1. Keep any part of a row
#check APulso.TimeContinuation.disc
#check APulso.MaskedCoast.mask
#check APulso.MaskedCoast.summable
#check APulso.MaskedCoast.univ
#check APulso.MaskedCoast.continuous
#check APulso.MaskedCoast.analytic
#check APulso.MaskedCoast.continuous_live
#check APulso.MaskedCoast.analytic_live
-- The finite order at an interior zero follows in the text.

-- §1.31.2. Can an average start working later?
#check APulso.MaskedCoast.residual
#check APulso.SheetReturn.equation
-- The comparison at every restart uses uniqueness in the paper.

-- §1.31.3. An integer that survives a restart
#check APulso.CancellationRecord.record
#check APulso.CancellationRecord.instant
#check APulso.CancellationRecord.subset_instant
#check APulso.CancellationRecord.restrict
#check APulso.CancellationRecord.simultaneous
#check APulso.CancellationRecord.finite_exceptions
#check APulso.CancellationRecord.fixed_of_frequently
#check APulso.CancellationRecord.countable_exceptions
#check APulso.CancellationRecord.exists_simultaneous
#check APulso.CancellationRecord.price
#check APulso.CancellationRecord.price_spec
#check APulso.CancellationRecord.generic_price
#check APulso.CancellationRecord.greatest_price

-- §1.31.4. What a forced run would have to pass through
#check APulso.MaskRecord.at_release
#check APulso.MaskRecord.feasible
#check APulso.MaskRecord.release_le
#check APulso.MaskRecord.record_gt
#check APulso.MaskRecord.price_gt_somewhere
#check APulso.MaskRecord.price_gt_generically
-- The input from the forced interval and the age comparison are by hand.

-- §1.31.5. Supply many outputs with the same rows
#check APulso.SharedShear.mem_band
#check APulso.SharedShear.band_card
#check APulso.SharedShear.launch
#check APulso.SharedShear.global
#check APulso.SharedShear.pulse
#check APulso.SharedShear.slot_injective
#check APulso.SharedShear.split
#check APulso.SharedShear.aligned
#check APulso.SharedShear.outside
#check APulso.SharedShear.combined_aligned
#check APulso.SharedShear.subsum
#check APulso.SharedShear.output
#check APulso.SharedShear.size
#check APulso.SharedShear.rate_eq
#check APulso.SharedShear.rate_card
#check APulso.SharedShear.grouped_eq
#check APulso.SharedShear.grouped_bound
#check APulso.SharedShear.phases
#check APulso.SharedShear.separated
#check APulso.SharedShear.nontrivial
#check APulso.SharedShear.phase_pair
#check APulso.SharedShear.label_count
#check APulso.SharedShear.deletion_count
#check APulso.SharedShear.robust

-- §1.31.6. Can the equal contributions be independent?
#check APulso.ShearJets.distinct
#check APulso.ShearJets.determinant
#check APulso.ShearJets.nonsingular
#check APulso.ShearJets.independent
#check APulso.ShearJets.traces
-- The derivative recurrence and its leading coefficients are by hand.

-- §1.31.7. A sign change invisible to all the deletions
-- The simultaneous change of signs and the derivative are by hand.

-- §1.31.8. What the shear cannot supply
#check APulso.SharedShear.output_sq
#check APulso.ShearJets.transfer_jet
#check APulso.ShearJets.delay
-- Identifying the transfer with the masked group uses the text.

-- §1.32.1. How to count a branching
-- The necessary condition is proved across §§1.32.2–13.

-- §1.32.2. An allowance at each output
#check APulso.SupplyBound.cheap_bound
#check APulso.SupplyBound.cheap_rows
#check APulso.SupplyBound.along
#check APulso.SupplyBound.deficit
#check APulso.SupplyBound.more
#check APulso.SupplyBound.many
#check APulso.SupplyLabels.sameLabel
#check APulso.SupplyLabels.touched
#check APulso.SupplyLabels.swap
#check APulso.SupplyLabels.label_symm
#check APulso.SupplyLabels.label_cost
#check APulso.SupplyLabels.deficit
#check APulso.SupplyLabels.retained
#check APulso.SupplyLabels.opposite
#check APulso.SupplyLabels.combined_positive
#check APulso.SupplyLabels.outside
#check APulso.SupplyLabels.eligible_swap
#check APulso.SupplyLabels.many

-- §1.32.3. What a row receives from an earlier date
#check APulso.RelayOmitted.failed
#check APulso.RelayOmitted.failed_convolution
-- (44) for the actual receiving direction and earlier masks.

-- §1.32.4. A finite number of steps to a branching
#check APulso.SupplyBound.eligible
-- The date and membership recursion is defined in the paper.

-- §1.32.5. How much can the same input do?
#check APulso.SupplyTree.count_eq
#check APulso.SupplyTree.Choice
#check APulso.SupplyTree.History
#check APulso.SupplyTree.distinct
-- The tree argument assumes an earlier choice outside each forbidden list.
-- The application to the actual dates and opposite keys is by hand.

-- §1.32.6. The inequality for rows left out
#check APulso.SupplyBound.missing
#check APulso.SupplyBound.uncovered
#check APulso.SupplyBound.rejected
-- The open tests, union over stages and heat comparison are by hand.

-- §1.32.7. Charge the shorter input
#check APulso.SupplyConvolution.kernel
#check APulso.SupplyConvolution.kernel_series
#check APulso.SupplyConvolution.row
#check APulso.SupplyConvolution.converges
#check APulso.SupplyConvolution.pairs
#check APulso.SupplyConvolution.bound
#check APulso.SupplyConvolution.norm_bound
#check APulso.SupplyConvolution.rest_sum
#check APulso.SupplyConvolution.rest_le
#check APulso.SupplyConvolution.residual
#check APulso.SupplyConvolution.rejected

-- §1.32.8. The cost outside every fixed depth
#check APulso.SupplyEnergy.gronwall
#check APulso.SupplyEnergy.energy
#check APulso.SupplyEnergy.uniform
#check APulso.SupplyEnergy.fourth
-- Lean checks the scalar estimate for a given integral inequality.
-- Testing the heat majorant and the induction over depth are by hand.

-- §1.32.9. The cost of the rows that remain
#check APulso.RelayArrival.cutoff
#check APulso.RelayArrival.action_bound
#check APulso.RelayArrival.large_Z
#check APulso.RelayArrival.attained_of_Z
-- The full field suffices here. General masks in (49) are by hand.

-- §1.32.10. Require both inputs at the first step
#check APulso.Arc.velocity_deriv
#check APulso.RelayBalanceX.velocity_rate
#check APulso.RelayBalanceX.work_bound
#check APulso.RelayBalanceX.rate
#check APulso.RelayBalanceX.balance
#check APulso.RelayBalanceX.log_balance

-- §1.32.11. Two different uses of a mixed product
#check APulso.RelayRejected.interpolate
#check APulso.RelayRejected.bound
#check APulso.RelayCost.critical_integrable
#check APulso.RelayAbsorb.absorb
#check APulso.RelayAbsorb.integrated
#check APulso.RelayAbsorb.large
#check APulso.RelayCritical.Omitted
#check APulso.RelayCritical.point
#check APulso.RelayCritical.cost_bound
#check APulso.RelayCritical.unbounded
-- Unboundedness uses the two integral estimates in (48) for capped rows.

-- §1.32.12. How many at once?
#check APulso.SupplyRoots.production
#check APulso.SupplyRoots.row
#check APulso.SupplyRoots.bill
#check APulso.SupplyRoots.excess
-- The passage to open intervals and the necessary condition (52) are by hand.

-- §1.32.13. A consequence at switch-off
#check APulso.MaskRecord.price_gt_generically
-- The finite cycle and the application at switch-off are by hand.

-- §1.33.1. A list with infinitely many names
#check APulso.RelayRank.cap
#check APulso.RelayRank.lower
#check APulso.RelayRank.upper
-- The conclusion for a missed horizon is assembled in the text.

-- §1.33.2. Stop each row separately
#check APulso.SupplyBound.uncovered
#check APulso.RelayStop.endValue
#check APulso.RelayMarks.Passing
#check APulso.RelayMarks.heatReceipt
#check APulso.RelayMarks.stage_min
#check APulso.RelayMarks.marked_succ
#check APulso.RelayMarks.passed
#check APulso.RelayMarks.earlier
#check APulso.RelayMarks.pair
#check APulso.RelayMarks.integrable
#check APulso.RelayMarks.marked_open
#check APulso.RelayMarks.stage_mono
#check APulso.RelayOmitted.start
#check APulso.RelayOmitted.step
#check APulso.RelayOmitted.stop

-- §1.33.3. Subtract at the same stage
#check APulso.RelayStop.excess
#check APulso.RelayStop.excess_bounds
#check APulso.RelayStop.within
#check APulso.RelayStop.last
#check APulso.RelayStop.all_stages
#check APulso.RelayStop.cancel
-- The actual comparison clips each iterate at the row length.
#check APulso.RelayClip.z
#check APulso.RelayClip.K_mono
#check APulso.RelayClip.K_add
#check APulso.RelayClip.omitted_le
#check APulso.RelayClip.P_le
-- The three-entry test of (54) is by hand.

-- §1.33.4. Run the product estimate the other way
#check APulso.RelayDual.test
#check APulso.RelayDual.projection
#check APulso.RelayDual.converges
#check APulso.RelayDual.bound

-- §1.33.5. A common estimate for two heat calculations
#check APulso.RelayHeat.row
#check APulso.RelayHeat.finite
#check APulso.RelayHeat.absorb
#check APulso.RelayHeat.bound
#check APulso.RelayArray.Controlled
#check APulso.RelayArray.Controlled.limit
#check APulso.RelayArray.Controlled.interpolate
#check APulso.RelayEstimate.bound
#check APulso.RelaySourceCost.convolution
#check APulso.RelaySourceCost.uniform
-- Finite heat estimates suffice for the dominated arrays.

-- §1.33.6. Pay at a different stage in each row
#check APulso.RelayRank.shift
#check APulso.RelayRank.diagonal
#check APulso.RelayClip.V_le
#check APulso.RelayClip.r_le
#check APulso.RelayDiagonal.bound
#check APulso.RelayDepth.field_cost
#check APulso.RelayDepth.diagonal

-- §1.33.7. Close the estimate after stopping
#check APulso.SupplyConvolution.norm_bound
#check APulso.RelayFirst.Zout
#check APulso.RelayFirst.below_free
#check APulso.RelayFirst.heat_row
#check APulso.RelayFirst.heat_finite
#check APulso.RelayFirst.uniform
#check APulso.RelayCritical.depth_one
-- At depth one the preceding depth omits no occupied input.
#check APulso.RelayDepth.recombine
#check APulso.RelayDepth.step
#check APulso.RelayDepth.uniform
#check APulso.RelayDepth.Bounded.omitted

-- §1.33.8. Which outputs can we afford to lose?
#check APulso.RelayRoots.threshold_le
#check APulso.RelayRoots.excess
#check APulso.RelayRoots.excess_div
#check APulso.RelayRoots.X_sum
#check APulso.RelayRoots.Z_sum
#check APulso.RelayRoots.production_sum
#check APulso.RelayRoots.removed
#check APulso.RelayRoots.retain
#check APulso.RelayRoots.witness
#check APulso.RelaySurplus.rows
#check APulso.RelaySurplus.critical
#check APulso.RelaySurplus.Unbounded
#check APulso.RelaySurplus.of_strict
#check APulso.RelaySurplus.date
#check APulso.RelaySurplus.Unbounded.obtain_date
#check APulso.RelayApplication.excess

-- §1.33.9. Pay for the keys we have already used
#check APulso.RelayLoss.weight
#check APulso.RelayLoss.charge
#check APulso.RelayLoss.single
#check APulso.RelayLoss.cost
#check APulso.RelayRank.cube_size
#check APulso.RelayLoss.list_bound
#check APulso.RelayLoss.deleted
#check APulso.RelayLoss.Budget
#check APulso.RelayLoss.loss

-- §1.33.10. Keep the contribution as well as the choice
#check APulso.RelayRank.outside
#check APulso.RelayLoss.retained
#check APulso.RelayLoss.fresh
-- The integration on passing dates and the sum over roots are by hand.

-- §1.33.11. Put both new names on the list
#check APulso.RelayChoice.Choice
#check APulso.RelayChoice.History
#check APulso.RelayChoice.allowance_le
#check APulso.RelayChoice.select
#check APulso.RelayChoice.distinct
#check APulso.RelayForest.Histories
#check APulso.RelayForest.Forest
#check APulso.RelayForest.histories
#check APulso.RelayForest.reserve
#check APulso.RelayForest.build
#check APulso.RelayNames.name_iff
#check APulso.RelayNames.Mark
#check APulso.RelayNames.AtRank
#check APulso.RelayNames.Split
#check APulso.RelayEarlier.empty
#check APulso.RelayEarlier.choose
#check APulso.RelayNames.Ready
#check APulso.RelayStarts.start
-- Three starting rows per root, each with its own history.

-- §1.33.12. One finite family for every list
#check APulso.RelayForest.combined_bound
#check APulso.RelayMenu.finite_family
#check APulso.RelayMenu.budget
#check APulso.RelayForest.finite_family
#check APulso.RelayNames.Fixed
#check APulso.RelayPersistence.mark
#check APulso.RelayPersistence.fixed
#check APulso.RelayActualForest.history
#check APulso.RelayActualForest.histories
#check APulso.RelayActualForest.names
#check APulso.RelayActualForest.Family
#check APulso.RelayActualForest.near
-- The additional conclusion for an unforced coast is by hand.

-- §1.33.13. Can the distinct choices carry the sum?
-- The statement (59) combines the following steps.

-- §1.33.14. The two other keys determine the third
#check APulso.RelayReuse.smaller
#check APulso.RelayReuse.projection
#check APulso.RelayReuse.place
#check APulso.RelayReuse.bound
#check APulso.RelayOrders.longest
#check APulso.RelayOrders.single
#check APulso.RelayVertices.incidence

-- §1.33.15. Paying at just one of the three places
#check APulso.RelayReuse.one
#check APulso.RelayReuse.assigned
#check APulso.RelayReuse.ratio
#check APulso.RelayOrders.Fits
#check APulso.RelayOrders.tested
#check APulso.RelayInputs.production_sq
#check APulso.RelaySurplus.selected_bound
#check APulso.RelaySurplus.small_at_date
#check APulso.RelaySurplus.sparse

-- §1.33.16. What one edge can account for
#check APulso.RelayPeel.total
#check APulso.RelayPeel.Result
#check APulso.RelayPeel.peel
#check APulso.RelayPeel.deleted_bound
#check APulso.RelayVertices.prune

-- §1.33.17. One set of pairs before any deletions
#check APulso.RelayReuse.lost_share
#check APulso.RelayReuse.survives
#check APulso.RelayPositive.select
#check APulso.RelayPositive.expand
#check APulso.RelayPositive.pruned
#check APulso.RelayPositive.surplus
#check APulso.RelayOpen.X_cont
#check APulso.RelayOpen.Z_cont
#check APulso.RelayOpen.interval
#check APulso.RelayDeletion.robust
#check APulso.RelayDeletion.current
#check APulso.RelayInterval.parameters
#check APulso.RelayInterval.Works
#check APulso.RelayInterval.interval
#check APulso.RelayApplication.uses
#check APulso.RelayApplication.outputs

-- §1.33.18. Change the assignments at every date
#check APulso.RelayReuse.dual
#check APulso.RelayHeat.finite
#check APulso.RelaySource.Admissible
#check APulso.RelaySource.of_representatives
#check APulso.RelaySource.one_output
#check APulso.RelaySource.d_measurable
#check APulso.RelaySource.source_series
#check APulso.RelayKernel.source_row
#check APulso.RelayKernel.full
#check APulso.RelayMotion.Selection
#check APulso.RelayMotion.heat

-- §1.33.19. What the inputs themselves had to receive
#check APulso.RelayReuse.input_mass
#check APulso.RelayReuse.receipts
#check APulso.RelayInputs.input_mass
#check APulso.RelayMotion.Current
#check APulso.RelayMotion.numerator
#check APulso.RelayActual.actual
#check APulso.RelayLate.Prefix
#check APulso.RelayLate.Budget
#check APulso.RelayLate.constant
#check APulso.RelayLate.Budget.late
#check APulso.RelayLate.Prefix.advance
#check APulso.RelayActual.Small
#check APulso.RelayActual.late
#check APulso.RelayActual.switching
#check APulso.RelayInterval.Window
#check APulso.RelayInterval.application
#check APulso.RelayCritical.first_window
#check APulso.RelayApplication.window
#check APulso.RelayApplication.switching
#check APulso.RelayTogether.Together
#check APulso.RelayTogether.application
#check APulso.RelayTogether.switching
-- The last result includes the finite family of forests on that interval.

-- §1.34.1. Two inputs and two outputs
#check APulso.SquarePacking.short
#check APulso.SquarePacking.ends_inj
#check APulso.SquarePacking.Square
#check APulso.SquarePacking.Square.card
#check APulso.SquareRate.partners
#check APulso.SquareRate.mark
#check APulso.SquareRate.mark_eq
#check APulso.SquarePacking.Square.integer_mark

-- §1.34.2. Almost the whole sum in fours
#check APulso.SquarePacking.Packing
#check APulso.SquarePacking.pack
#check APulso.SquarePacking.Packing.sum
#check APulso.Squares.scale
#check APulso.Squares.share
#check APulso.Squares.Return
#check APulso.Squares.Return.share
#check APulso.Squares.Return.mass
#check APulso.Squares.Return.rate
#check APulso.Squares.application

-- §1.34.3. How many outputs can two inputs share?
#check APulso.SquarePacking.Low.common
#check APulso.SquarePlane.plane_count
#check APulso.SquarePlane.parallel_count

-- §1.34.4. Add the common columns
#check APulso.SquarePlane.common_bound
#check APulso.SquareMatrix.bound
#check APulso.SquarePacking.Low.test
#check APulso.SquarePacking.Low.shell
#check APulso.SquareCharge.shell
#check APulso.SquareCharge.below
#check APulso.SquareTail.below_cut

-- §1.34.5. Keep the largest partners
#check APulso.SquareWeights.y_sum
#check APulso.SquareWeights.w_sum
#check APulso.SquareChange.paired_block
#check APulso.SquareBlock.small
#check APulso.SquareLargest.largest
#check APulso.SquareBlock.selected
#check APulso.SquareBlock.large

-- §1.34.6. Why there is no logarithm
#check APulso.SquareLargest.squared
#check APulso.SquareLargest.bound
#check APulso.SquarePartition.partition
#check APulso.SquareShell.bound
#check APulso.SquareTail.above
#check APulso.SquareTail.remainder

-- §1.34.7. Which rows have changed?
#check APulso.SquareChange.edge
#check APulso.SquareChange.contribution
#check APulso.SquareChange.mass
#check APulso.SquareChange.discrepancy
#check APulso.SquareChange.changed

-- §1.34.8. What does the motion do with the mark?
#check APulso.SquareRate.ratio
#check APulso.SquareRate.decay_difference
#check APulso.SquareRate.adjustment
#check APulso.SquareRate.contribution_rate
#check APulso.SquareRate.balance
#check APulso.SquareRate.log_ratio_rate
#check APulso.SquareRate.stationary_iff
#check APulso.SquareRate.swap_rows
#check APulso.SquareRate.compensation_swap
#check APulso.Squares.rate
#check APulso.Squares.on_arc

-- §1.34.9. Three coasts through the same four readings
#check APulso.SquareExample.launch
#check APulso.SquareExample.global
#check APulso.SquareExample.drive_row
#check APulso.SquareExample.opening
#check APulso.SquareExample.mark_value
#check APulso.SquareExample.balance_eq
#check APulso.SquareExample.rate
#check APulso.SquareExample.Reading
#check APulso.SquareExample.reading_range
#check APulso.SquareExample.table

-- §1.34.10. Keep even the participating coefficients
#check APulso.SquareExample.Extended.launch
#check APulso.SquareExample.Extended.row_rate
#check APulso.SquareExample.Extended.balance_eq
#check APulso.SquareExample.preparation
#check APulso.SquareExample.Prescribed
#check APulso.SquareExample.Prescribed.opening
#check APulso.SquareExample.Prescribed.balance_eq
#check APulso.SquareExample.Prescribed.rate
#check APulso.SquareExample.every_rate
#check APulso.SquareExample.same_elsewhere
#check APulso.SquareExample.opposite_norm

-- §1.35.1. Supply the rows in two instalments
#check APulso.SquareRemainder.supply
#check APulso.SquareRemainder.read
#check APulso.SquareRemainder.contribution_add
#check APulso.SquareRemainder.response_append
#check APulso.SquareRemainder.log_rate

-- §1.35.2. How much room is left?
#check APulso.Brocot.incoming_sum
#check APulso.ReturnQuota.at_output
#check APulso.RelayRoots.Z_sum
#check APulso.SquareCompletion.diameter
#check APulso.SquareDistance.inverse_fifth
#check APulso.SquareDistance.distance

-- §1.35.3. Can we do this away from the start?
#check APulso.ShearBand.geometric_band
#check APulso.ShearBand.geometric_infinite
#check APulso.ShearBand.geometric_positive
#check APulso.ShearBand.drive
#check APulso.ShearBand.Rows
#check APulso.ShearBand.Rows.unique
#check APulso.ShearBand.heat_bound
#check APulso.ShearBand.start_global
#check APulso.ShearBand.start_law
#check APulso.ShearBand.start_real

-- §1.35.4. Specify a band at the far end
#check APulso.ShearBand.Rows.gap_bound
#check APulso.ShearBand.Rows.high_terminal
#check APulso.ShearBand.Rows.low_injective
#check APulso.ShearBand.basis
#check APulso.ShearBand.prescribe_low
#check APulso.ShearBand.approximate

-- §1.35.5. The reading outside every band
#check APulso.ShearBand.mark
#check APulso.ShearBand.contribution
#check APulso.ShearBand.log_rate
#check APulso.ShearBand.weights_unbounded
#check APulso.ShearBand.invisible
#check APulso.ShearBand.prescribe
#check APulso.ShearBand.prescribe_coast
#check APulso.ShearBand.prescribe_square

-- §1.35.6. Ask the next question inside the interval
#check APulso.ShearBand.every_rate
#check APulso.ShearBand.shear_row
#check APulso.ShearBand.vertical_row
#check APulso.ShearBand.off_line

-- §1.35.7. Which choices have we made?
-- The assembly over infinitely many lines is by hand.
#check APulso.ShearBand.Rows.detect
#check APulso.ShearBand.detect_square
#check APulso.SquareWeights.longest_le_other
#check APulso.SquareChange.longest_weight
#check APulso.SquareChange.weighted
#check APulso.SquareLong.tail

-- §1.36.1. Keep the damping in the comparison
#check APulso.Release.stopped_from
#check APulso.QuarterComparison.one_sided
#check APulso.QuarterComparison.compare

-- §1.36.2. Where must the larger reading be positive?
#check APulso.QuarterSegment.bound
#check APulso.QuarterFlow.Reads
#check APulso.QuarterFlow.release
#check APulso.QuarterStability.finite
#check APulso.QuarterStability.attainment
#check APulso.QuarterStability.release

-- §1.36.3. One radius for the whole coast
#check APulso.QuarterFlow.Envelope.bound
#check APulso.QuarterStability.fresh
#check APulso.QuarterStability.switching
#check APulso.QuarterStability.of_zero
#check APulso.QuarterStability.attainment_price
#check APulso.QuarterStability.switching_price
#check APulso.SquareSafety.coast_cap
#check APulso.SquareSafety.fresh_lower
#check APulso.SquareSafety.safe
#check APulso.SquareSafety.uniform
#check APulso.SquareSafety.attainment_price

-- §1.37.1. Keep almost the whole sum
#check APulso.SquarePrice.Applies
#check APulso.SquareWindow.Window
#check APulso.SquareWindow.application

-- §1.37.2. Which lengths carry the sum?
#check APulso.RelayLate.Prefix.energy_le
#check APulso.SquareShort.small_share
#check APulso.SquareShort.concentration
#check APulso.SquareShort.low

-- §1.37.3. Leave an eighth on the shorter input
#check APulso.SquareLong.shells
#check APulso.SquareLong.cost
#check APulso.SquareLong.high

-- §1.37.4. Pay for all the divisions together
#check APulso.SquareSensitivity.edge
#check APulso.SquareErrors.weight
#check APulso.SquareErrors.bound
#check APulso.SquareErrors.discard

-- §1.37.5. Put the comparison back in order
#check APulso.SquareRepair.repair
#check APulso.SquareRepair.kept
#check APulso.SquareRepair.interval
#check APulso.SquareScreen.tests
#check APulso.SquareScreen.cost
#check APulso.SquareScreen.discard
#check APulso.SquareScreen.interval
#check APulso.SquareParameters.choose
#check APulso.SquareParameters.Uniform.later

-- §1.37.6. What has to be paid on the way out?
#check APulso.SquareSensitivity.single
#check APulso.SquareSensitivity.four
#check APulso.SquarePrice.records
#check APulso.SquarePrice.price
#check APulso.SquarePrice.at_date
#check APulso.SquarePrice.polynomial_row
#check APulso.SquarePrice.Applies.cheaper
#check APulso.SquarePrice.Applies.polynomial_price

-- §1.37.7. A change of sign at a distance
#check APulso.SquareFlip.flip
#check APulso.SquareFlip.row
#check APulso.SquareFlip.size
#check APulso.SquareFlip.band
#check APulso.SquareFlip.drive_sum
#check APulso.SquareFlip.balance_sum
#check APulso.SquareFlip.additive

-- §1.37.8. Can the same allowance be spent at every gap?
#check APulso.SquareFlip.jump
#check APulso.SquareSensitivity.four_states
#check APulso.SquareFlip.Diameter
#check APulso.SquareFlip.diameter
#check APulso.SquareFlip.extremes
#check APulso.SquareFlip.Variation
#check APulso.SquareFlip.Diameter.variation
#check APulso.SquareFlip.Diameter.polynomial

-- §1.38.1. Move one place
#check APulso.ResidueTree.residue
#check APulso.ResidueTree.refines
#check APulso.ResidueTree.children
#check APulso.ResidueTree.children_bound
#check APulso.ResidueCarry.carry
#check APulso.ResidueCarry.carry_value
#check APulso.ResidueCarry.digits_residue
#check APulso.ResidueCarry.four
#check APulso.ResidueCarry.five

-- §1.38.2. Count the paths that have few choices
#check APulso.ResidueTree.separate
#check APulso.ResidueTree.Sparse
#check APulso.ResidueTree.leaves
#check APulso.ResidueTree.count
#check APulso.ResidueBases.count

-- §1.38.3. Turn the count into a share
#check APulso.ResidueCount.low
#check APulso.ResidueCount.high
#check APulso.ResidueShare.low
#check APulso.ResidueShare.high
#check APulso.ResidueShare.share

-- §1.38.4. Which splits have company?
#check APulso.ResidueNow.Branches
#check APulso.ResidueNow.sparse
#check APulso.ResidueNow.threshold

-- §1.38.5. Use the shorter input only once
#check APulso.SquareShort.inverse
#check APulso.ResidueInput.mass

-- §1.38.6. Count at the earlier output
#check APulso.ResidueSource.Linear
#check APulso.ResidueSource.Weighted.orders
#check APulso.ResidueSource.Linear.cost
#check APulso.ResidueSource.Selection
#check APulso.ResidueSource.heat

-- §1.38.7. Let each row choose for itself
#check APulso.ResidueReceipt.paste
#check APulso.ResidueReceipt.Small
#check APulso.ResidueReceipt.linear_bound
#check APulso.ResidueReceipt.Bound.inputs
#check APulso.ResidueBridge.charge
#check APulso.ResidueBridge.share

-- §1.38.8. Put back the signs
#check APulso.ResidueEligible.mask
#check APulso.ResidueEligible.measurable
#check APulso.ResidueEligible.retained
#check APulso.ResidueMask.thin
#check APulso.ResidueMask.selection
#check APulso.ResidueRemainder.remaining
#check APulso.ResidueRemainder.bound
#check APulso.ResidueEarlier.witness
#check APulso.ResidueEarlier.linear

-- §1.38.9. Which choices can we make together?
#check APulso.RelayInterval.parameters_at
#check APulso.SquareWindow.OnDate
#check APulso.SquareWindow.WindowAt
#check APulso.SquareWindow.application_at
#check APulso.ResidueBridge.keep
#check APulso.ResidueBridge.together
#check APulso.ResidueMotion.Both
#check APulso.ResidueWindow.Window
#check APulso.ResidueWindow.application

-- §1.38.10. What would it cost to keep five?
#check APulso.ResidueSource.Quadratic.cost
#check APulso.ResidueSource.quadratic_heat
#check APulso.ResidueReceipt.quadratic_bound
#check APulso.ResidueMask.quadraticSelection
#check APulso.ResidueEarlier.quadratic
#check APulso.ResidueMotion.extra
#check APulso.ResidueMotion.on_arc

-- §1.38.11. Stop before adding the outputs
#check APulso.ResidueLocal.row
#check APulso.ResidueLocal.small
#check APulso.ResiduePoint.positive
#check APulso.ResiduePoint.surviving
#check APulso.ResiduePoint.retained
#check APulso.ResiduePoint.pair
#check APulso.ResidueDirect.discarded
#check APulso.ResidueDirect.all_rows

-- §1.38.12. Is the next choice available?
#check APulso.ResidueHistory.Pass
#check APulso.ResidueHistory.fiber
#check APulso.ResidueHistory.Choice
#check APulso.ResidueHistory.Trail
#check APulso.ResidueHistory.Follow
#check APulso.ResidueHistory.step
#check APulso.ResidueHistory.atStage
#check APulso.ResidueHistory.history

-- §1.38.13. Two different splits at the same date
#check APulso.ResidueItinerary.Different
#check APulso.ResidueItinerary.Different.unordered
#check APulso.ResidueItinerary.Different.separated
#check APulso.ResidueItinerary.alternative
#check APulso.ResidueItinerary.exists_level
#check APulso.ResidueItinerary.Next
#check APulso.ResidueItinerary.Choices
#check APulso.ResidueItinerary.renew

-- §1.38.14. Set the thresholds before the depth
#check APulso.ResidueReturns.threshold
#check APulso.ResidueReturns.Window
#check APulso.ResidueReturns.application
#check APulso.ResidueReturns.binary

-- §1.39.1. Find the first missing date
#check APulso.TerminalFirst.cutoff
#check APulso.TerminalFirst.first
#check APulso.TerminalRows.Run
#check APulso.TerminalJoin.Joins

-- §1.39.2. Supply every row
#check APulso.TerminalRows.Run.increment
#check APulso.TerminalRows.Run.error
#check APulso.TerminalRows.Run.existsUnique
#check APulso.TerminalRows.Run.admissible
#check APulso.TerminalRows.Run.trace_eq
#check APulso.TerminalRows.Run.weak

-- §1.39.3. What can a squared distance add?
#check APulso.TerminalRows.Run.energy_limit
#check APulso.TerminalRows.Run.gap_nonneg
#check APulso.TerminalRows.Run.distance
#check APulso.TerminalRows.Run.two_tests
#check APulso.TerminalRows.Run.probes_iff
#check APulso.TerminalRows.Run.tails
#check APulso.TerminalMass.tails_first
#check APulso.TerminalRows.Run.strong_iff
#check APulso.TerminalRows.Run.strong_iff_tight
#check APulso.TerminalRows.Run.gap_zero

-- §1.39.4. Name the state and try to join
#check APulso.TerminalJoin.join_at
#check APulso.TerminalJoin.criterion
#check APulso.TerminalJoin.samples
#check APulso.TerminalJoin.escape
#check APulso.TerminalJoin.escape_outside
#check APulso.TerminalJoin.fresh

-- §1.39.5. What does the head do to the tail?
#check APulso.TerminalHead.action
#check APulso.TerminalHead.append
#check APulso.TerminalHead.converges
#check APulso.TerminalHead.tends
#check APulso.TerminalHead.tail

-- §1.39.6. Put both derivatives on the fixed partner
#check APulso.TerminalLaplacian.wiener_le
#check APulso.TerminalLaplacian.discount
#check APulso.TerminalLaplacian.criterion
#check APulso.TerminalPartner.large
#check APulso.TerminalPartner.tendsto_lap_pairing_h2
#check APulso.TerminalPartner.transfer
#check APulso.TerminalPartner.fixed
#check APulso.TerminalPartner.costs

-- §1.39.7. Choose the dates before the cancellations
#check APulso.TerminalDigit.mix_le
#check APulso.TerminalDigit.gain
#check APulso.TerminalDates.Dates
#check APulso.TerminalDates.select
#check APulso.TerminalPartner.list

-- §1.39.8. Can a later choice undo this one?
#check APulso.TerminalHead.past
#check APulso.TerminalHead.robust
#check APulso.TerminalList.dates
#check APulso.TerminalList.stable
#check APulso.TerminalList.alternates
#check APulso.TerminalComparison.Witness.rough

-- §1.39.9. Ask the trace for zero
#check APulso.TerminalDigit.cancel_pair
#check APulso.TerminalList.cancel
#check APulso.TerminalComparison.witness
#check APulso.TerminalComparison.Witness.heads
#check APulso.TerminalComparison.Witness.alternates
#check APulso.TerminalComparison.Witness.at_candidate
#check APulso.TerminalComparison.Interchange
#check APulso.TerminalComparison.criterion
#check APulso.TerminalComparison.first

-- §1.39.10. Must we know how far we are from the end?
#check APulso.TerminalSelection.Pass
#check APulso.TerminalSelection.Pass.size
#check APulso.TerminalSelection.Pass.overlap
#check APulso.TerminalSelection.Pass.stable
#check APulso.TerminalSelection.extend
#check APulso.TerminalSelection.bounded
#check APulso.TerminalSelection.towards

-- §1.40.1. Ask the other input
#check APulso.LineMotion.balance
#check APulso.LineMotion.payment

-- §1.40.2. How often can one input pay?
#check APulso.LineSupply.high
#check APulso.LineSupply.high_cont
#check APulso.LineSupply.nonlinear
#check APulso.LineBudget.geometric
#check APulso.LineBudget.pay
#check APulso.LineBudget.integrable
#check APulso.LineBudget.total

-- §1.40.3. Different dates in every band
#check APulso.LineScale.dyadic_row_bound_h3
#check APulso.LineScale.Envelope
#check APulso.LinePeak.bill
#check APulso.LinePeak.envelope
#check APulso.LinePeak.exists_envelope
#check APulso.LineScale.Envelope.assemble

-- §1.40.4. A selection that can change with every use
#check APulso.LineScale.Thin
#check APulso.LineScale.Thin.high
#check APulso.LineScale.Envelope.sparse

-- §1.40.5. A few keys on every line
#check APulso.LineCover.Same
#check APulso.LineCover.line
#check APulso.LineCover.varying
#check APulso.LineCover.Covered
#check APulso.LineCover.Covered.thin
#check APulso.LineCover.Sparse
#check APulso.LineCover.cost
#check APulso.LineCover.Sparse.thin
#check APulso.LineCover.combined
#check APulso.LineCover.obstruction

-- §1.40.6. Change the output too
#check APulso.LineOutput.term
#check APulso.LineOutput.bound
#check APulso.LineOutput.products
#check APulso.LineOutput.small
#check APulso.LineOutput.term_limit
#check APulso.LineOutput.one
#check APulso.LineOutput.substitution

-- §1.40.7. Pay with different parts of the same row
#check APulso.LineDefect.parallel
#check APulso.LineDefect.factor
#check APulso.LineDefect.cost
#check APulso.LineDefect.cost_sum
#check APulso.LineDefect.term_le
#check APulso.LineDefect.term_sum
#check APulso.LineDefect.cut
#check APulso.LineDefect.capture
#check APulso.LineDefect.thin
#check APulso.LineDefect.orders
#check APulso.LineDefect.uniform
#check APulso.LineDefect.tendsto

-- §1.40.8. Keep the sign of the discrepancy
#check APulso.LineDemand.direction
#check APulso.LineDemand.read
#check APulso.LineMatch.pair
#check APulso.LineMatch.Aligned
#check APulso.LineMatch.outside
#check APulso.LineMatch.retain
#check APulso.LineMatch.pair_sum
#check APulso.LineMatch.select
#check APulso.LineMatch.extract
#check APulso.LineDemand.Supply
#check APulso.LineDemand.discrepancy

-- §1.40.9. Many times on many lines at once
#check APulso.LineMatch.comparable
#check APulso.LineCrowd.Many
#check APulso.LineCrowd.find
#check APulso.LineDemand.Supply.many

-- §1.40.10. Let the neighbors exchange jobs
#check APulso.LineLink.link
#check APulso.LineLink.swap
#check APulso.LineLink.reverse
#check APulso.LineLink.pair_bound
#check APulso.LineLink.bound
#check APulso.LineLink.full
#check APulso.LineLink.limit

-- §1.40.11. A continued fraction for how far back
#check APulso.LinePath.Chain
#check APulso.LinePath.rate
#check APulso.LinePath.rate_bounds
#check APulso.LinePath.fraction

-- §1.40.12. Which vertices have to pay?
-- Sharpness via sine weights on separate prepared states is by hand.
#check APulso.LinePath.path
#check APulso.LinePath.ends
#check APulso.LinePath.short
#check APulso.LinePath.split

-- §1.40.13. A threshold for consecutive uses
#check APulso.LinePath.Good
#check APulso.LinePath.Good.order
#check APulso.LinePath.loss
#check APulso.LinePath.runs

-- §1.40.14. How far to mark a return
#check APulso.LinePath.rate_two
#check APulso.LinePath.consecutive

-- §1.40.15. A loss on every sufficiently large finite set
#check APulso.LineWork.drop
#check APulso.LineWork.allowance_integrable
#check APulso.LineWork.no_gap

-- §1.40.16. Both signs at the same date
#check APulso.LineWork.work
#check APulso.LineWork.loss
#check APulso.LineWork.outward
#check APulso.LineWork.balance
#check APulso.LineWork.opposite

-- §1.40.17. The outputs and their own inputs
#check APulso.LineWork.charge
#check APulso.LineWork.sparse
#check APulso.LineWork.allowance
#check APulso.LineWork.allowance_sum
#check APulso.LineWork.Supported
#check APulso.LineWork.sources
#check APulso.LineWork.few
#check APulso.LineWork.lines
#check APulso.LineWork.removed

-- §1.40.18. What a positive gap would require
#check APulso.LineWork.Side
#check APulso.LineWork.both
#check APulso.LineWork.Side.positive
#check APulso.LineWork.Side.occupied
#check APulso.LineWork.Side.survives
#check APulso.LineWork.Side.many

-- §1.41.1. Add the helper
#check APulso.CutFlow.edge
#check APulso.CutFlow.reverse
#check APulso.CutFlow.received
#check APulso.CutFlow.sent
#check APulso.CutFlow.internal
#check APulso.CutFlow.out
#check APulso.CutFlow.cross
#check APulso.CutFlow.landing
#check APulso.CutFlow.out_insert
#check APulso.CutFlow.landing_insert
#check APulso.CutFlow.relay
#check APulso.CutFlow.insert_helper
#check APulso.CutFlow.no_restart

-- §1.41.2. A quantity we can recover
#check APulso.CutFlow.integrable
#check APulso.CutFlow.edge_integrable
#check APulso.CutFlow.balance
#check APulso.CutFlow.force_sum
#check APulso.CutFlow.restart

-- §1.41.3. Where to take the absolute value
#check APulso.CutFlow.rows
#check APulso.CutFlow.at_state

-- §1.41.4. The length of a destination
#check APulso.CutFlow.at_target
#check APulso.CutFlow.reach
#check APulso.CutFlow.price
#check APulso.CutFlow.pay
#check APulso.CutFlow.total

-- §1.41.5. How far to go
#check APulso.CutFlow.between
#check APulso.CutFlow.cancel
#check APulso.CutFlow.Covers
#check APulso.CutFlow.miss
#check APulso.CutFlow.advance
#check APulso.CutFlow.covers
#check APulso.CutFlow.vanish
#check APulso.CutFlow.finite
#check APulso.CutFlow.layer
#check APulso.CutFlow.near

-- §1.41.6. Change both ends
#check APulso.CutFlow.step_two
#check APulso.CutFlow.step
#check APulso.CutFlow.repeated
#check APulso.CutFlow.skip
#check APulso.CutFlow.late_start

-- §1.41.7. Where is the third row?
#check APulso.CutFlow.third
#check APulso.CutFlow.old_card
#check APulso.CutFlow.removed_bound
#check APulso.CutFlow.kept
#check APulso.CutFlow.confined

-- §1.41.8. Did the same rows send it on?
#check APulso.CutFlow.signed
#check APulso.CutFlow.lesser
#check APulso.CutFlow.side
#check APulso.CutFlow.middle_identity
#check APulso.CutFlow.middle
#check APulso.CutFlow.middle_difference

-- §1.41.9. What stays at a row?
#check APulso.CutFlow.loss
#check APulso.CutFlow.gain
#check APulso.CutFlow.loss_bound
#check APulso.CutFlow.criterion

-- §1.41.10. Use the sign before discarding it
#check APulso.CutFlow.signed_gain_row
#check APulso.CutFlow.gain_row
#check APulso.CutFlow.signed_weighted
#check APulso.CutFlow.weighted
#check APulso.CutFlow.losses
#check APulso.CutFlow.linear
#check APulso.CutFlow.quadratic

-- §1.41.11. A single interval suffices
#check APulso.CutFlow.prefix_Z
#check APulso.CutFlow.joins_of_Z
#check APulso.CutFlow.joins_of_gain
#check APulso.CutFlow.absolute_of_joins
#check APulso.CutFlow.criterion_weight

-- §1.41.12. Move the cut twice as far
#check APulso.CutFlow.ball
#check APulso.CutFlow.mem_ball
#check APulso.CutFlow.ringAt
#check APulso.CutFlow.distances
#check APulso.CutFlow.count
#check APulso.CutFlow.compare
#check APulso.CutFlow.ring_sum
#check APulso.CutFlow.losses_linear
#check APulso.CutFlow.changeAt
#check APulso.CutFlow.change_eq
#check APulso.CutFlow.change_criterion
#check APulso.CutFlow.change_diverges

-- §1.41.13. A unit through every cut
#check APulso.CutChain.edge
#check APulso.CutChain.reverse
#check APulso.CutChain.row
#check APulso.CutChain.finite_cut
#check APulso.CutChain.unit
#check APulso.CutChain.transfer
#check APulso.CutChain.orders
#check APulso.CutChain.not_summable

-- §1.41.14. How much did each repetition cost?
#check APulso.CutChain.price
#check APulso.CutChain.total
#check APulso.CutChain.pay
#check APulso.CutChain.necessary

-- §1.41.15. Let the layers keep a little
#check APulso.CutLeak.amount
#check APulso.CutLeak.reverse
#check APulso.CutLeak.transfer
#check APulso.CutLeak.pay
#check APulso.CutLeak.total
#check APulso.CutLeak.gain_eq
#check APulso.CutLeak.loss_eq
#check APulso.CutLeak.gain_total
#check APulso.CutLeak.finite_cut
#check APulso.CutLeak.lower
#check APulso.CutLeak.exhaust
#check APulso.CutLeak.layer_moment
#check APulso.CutLeak.not_summable
#check APulso.CutLeak.subcritical

-- §1.41.16. Who supplies the price?
#check APulso.CutFlow.hot
#check APulso.CutFlow.hot_nn
#check APulso.CutFlow.hot_integrable
#check APulso.CutFlow.heatTail
#check APulso.CutFlow.flux
#check APulso.CutFlow.hot_bound
#check APulso.CutFlow.hot_boundary
#check APulso.CutFlow.input_tail

-- §1.41.17. How fast can the excess disappear?
#check APulso.CutFlow.far_price
#check APulso.CutFlow.radial_now
#check APulso.CutFlow.radial_bound
#check APulso.CutFlow.ball_atTop
#check APulso.CutFlow.flux_limit
#check APulso.CutFlow.lower_of_bounds
#check APulso.CutFlow.radial_excess
#check APulso.CutFlow.half_tail
#check APulso.CutFlow.half_moment

-- §1.41.18. Try the table again
#check APulso.CutLeak.subcritical
#check APulso.CutFlow.radial_excess
#check APulso.CutFlow.half_moment

-- §1.42.1. A four worth eighteen
#check APulso.Ace.position
#check APulso.Ace.Complete
#check APulso.Ace.play
#check APulso.Ace.ace_values
#check APulso.Ace.six
#check APulso.Ace.seven
#check APulso.Ace.move
#check APulso.Ace.continuations

-- §1.42.2. Walk the hole round
#check APulso.Ace.recover
#check APulso.Ace.distinct
#check APulso.Ace.one_hole
#check APulso.Ace.no_wrap
#check APulso.Ace.full_suit
#check APulso.Ace.lift_bonus
#check APulso.Ace.vacancies
#check APulso.Ace.low_gap
#check APulso.Ace.high_gap
#check APulso.Ace.both
#check APulso.Ace.must_change
#check APulso.Ace.choose_change

-- §1.42.3. Give every row the same middle date
#check APulso.CutFlow.score
#check APulso.CutFlow.extra
#check APulso.CutFlow.split_row
#check APulso.CutFlow.received_eq
#check APulso.CutFlow.received_sum
#check APulso.CutFlow.extra_eq
#check APulso.SignedOverlap.term
#check APulso.SignedOverlap.hasSum_abs_sub
#check APulso.SignedOverlap.tsum_gain_eq
#check APulso.CutFlow.outWork_eq
#check APulso.CutFlow.workOverlap_eq
#check APulso.CutFlow.totalAbs_split
#check APulso.CutFlow.extra_eq_totalAbs_sub_overlap

-- §1.42.4. Which total reaches the end?
#check APulso.CutFlow.late
#check APulso.CutFlow.received_limit
#check APulso.CutFlow.extra_limit
#check APulso.SignedOverlap.tendsto_overlap_zero
#check APulso.CutFlow.workOverlap_limit
#check APulso.CutFlow.totalAbs_remainder_limit
#check APulso.CutFlow.totalAbs_limit
#check APulso.CutFlow.extra_limit_of_totalAbs
#check APulso.CutFlow.attained_totalAbs
#check APulso.CutFlow.attained_score_limit
#check APulso.CutFlow.attained_totalAbs_limit
#check APulso.CutFlow.attained_totalAbs_cont_iff
#check APulso.CutFlow.balance_error_le
#check APulso.CutFlow.selectedExtra
#check APulso.CutFlow.selectedExtra_common
#check APulso.CutFlow.selected_gain_uniform
#check APulso.CutFlow.selected_gain_limit
#check APulso.CutFlow.selectedExtra_error_limit
#check APulso.CutFlow.selectedExtra_summable_iff
#check APulso.CutFlow.selectedExtra_limit_iff
#check APulso.CutFlow.selected_summable_iff
#check APulso.CutFlow.selected_error_limit
#check APulso.CutFlow.selected_energy_limit_iff
#check APulso.CutFlow.selected_dates
#check APulso.CutFlow.selectedExtra_summable_iff_energy
#check APulso.CutFlow.selectedExtra_iff_energy

-- §1.42.5. How fast can an old loss change?
#check APulso.CutFlow.lossBudget
#check APulso.CutFlow.lossSpeed
#check APulso.CutFlow.lossSpeed_total
#check APulso.CutFlow.loss_lipschitz
#check APulso.CutFlow.overlap_eq
#check APulso.CutFlow.overlap_bound
#check APulso.SignedOverlap.neg_part_sub_term
#check APulso.CutFlow.gain_sub_rowOverlap
#check APulso.CutFlow.workOverlap_uniform
#check APulso.CutFlow.workOverlap_abs_bound
#check APulso.CutFlow.score_sub_workOverlap_bound
#check APulso.BalancedDates.compensate
#check APulso.CutFlow.outWork_compensate

-- §1.42.6. Four tests at one row
#check APulso.CutFlow.peakRow
#check APulso.CutFlow.peakRow_bound
-- The two strips of a forced motion are computed by hand.

-- §1.42.7. Which start can we move?
#check APulso.CutFlow.peak
#check APulso.CutFlow.peak_sandwich
#check APulso.CutFlow.peakEnd
#check APulso.CutFlow.peak_end_limit
#check APulso.CutFlow.peak_end_sandwich
#check APulso.CutFlow.extra_loss_bound
#check APulso.CutFlow.extra_row_peak
#check APulso.CutFlow.attained_extra_limit
#check APulso.CutFlow.extra_peak_bound
#check APulso.CutFlow.peak_limit
#check APulso.CutFlow.extra_moving_start
-- The range of totals with separate dates is a hand argument.

-- §1.42.8. A rate when the gap is zero
#check APulso.CutFlow.Small
#check APulso.CutFlow.totalAbs
#check APulso.CutFlow.totalAbs_eq
#check APulso.CutFlow.extra_totalAbs_half
#check APulso.CutFlow.extra_peak_rate
#check APulso.CutFlow.small_iff_totalAbs
#check APulso.CutFlow.absolute_linear_of_joins
#check APulso.CutFlow.small_of_joins

-- §1.42.9. Leave room for the force
#check APulso.CutFlow.missed_slope
#check APulso.CutFlow.missed_slope_bound

-- §1.42.10. Make the unknown term disappear
#check APulso.CutFlow.watch
#check APulso.CutFlow.watch_deriv
#check APulso.CutFlow.watch_identity
#check APulso.CutFlow.watch_lower
#check APulso.CutFlow.terminal_out_rate
#check APulso.CutFlow.watchRow_rate

-- §1.42.11. Keep the list through the interval
#check APulso.CutFlow.finite_slope
#check APulso.CutFlow.watchSum_continuous
#check APulso.CutFlow.watchSum_rate
#check APulso.CutFlow.clock_impossible
#check APulso.CutFlow.workThreshold
#check APulso.CutFlow.joins_of_totalAbs_bound
#check APulso.CutFlow.joins_of_small
#check APulso.CutFlow.totalAbs_criterion
#check APulso.CutFlow.extra_criterion
#check APulso.CutFlow.endpoint_test
-- The recurrence on short intervals is a hand argument.

-- §1.42.12. How far must the next date be?
#check APulso.CutFlow.short_step
#check APulso.CutFlow.RootDrop
#check APulso.CutFlow.drop_test

-- §1.42.13. Try to take one step
#check APulso.CutFlow.Short
#check APulso.CutFlow.AfterHalf
#check APulso.CutFlow.totalAbs_of_score_drop
#check APulso.CutFlow.small_of_root_drop
#check APulso.CutFlow.attained_test
#check APulso.CutFlow.midpoint_test
#check APulso.CutFlow.later_test

-- §1.42.14. Let the last date be chosen last
#check APulso.CutFlow.peakRow_speed
#check APulso.CutFlow.peak_approx
#check APulso.CutFlow.peakThreshold
#check APulso.CutFlow.missed_score_bound

-- §1.42.15. Take out the largest readings
#check APulso.CutFlow.out_small
#check APulso.CutFlow.peak_card_small
#check APulso.CutFlow.missed_witness_bound
#check APulso.CutFlow.missed_witness_scale

-- §1.42.16. At the middle date itself
#check APulso.CutFlow.rowRate
#check APulso.CutFlow.matched
#check APulso.CutFlow.matched_pos
#check APulso.CutFlow.peakRow_right
#check APulso.CutFlow.matched_sum_lower
#check APulso.CutFlow.missed_joint_bound
#check APulso.CutFlow.missed_joint_scale
#check APulso.CutFlow.missed_many

-- §1.42.17. How much of the hand must stay together?
#check APulso.CutFlow.matched_summable
#check APulso.CutFlow.matchedRate
#check APulso.CutFlow.matched_criterion
#check APulso.CutFlow.matchedThreshold_eq
#check APulso.CutFlow.missed_matched_bound
#check APulso.CutFlow.matched_threshold_criterion
#check APulso.CutFlow.matched_limsup_criterion

-- §2.1. Catch the return
-- The numerical references in §§2.1–16 use examples/freeboard/ in
-- the lab edition at 30e34ed. See paper/README.md, Older calculations.
-- The stroke and spill are measured in examples/freeboard/check.mjs.

-- §2.2. What starts the hoop?
-- The hoop is measured in examples/freeboard/hoop.mjs.
#check Water.contact_layers
#check Water.Station.Reading
#check Water.Station.measure_state
#check Water.Station.saved
#check Water.surface_eq
#check Water.Surface.return_iff

-- §2.3. Can the surface turn around on its own?
#check Water.slow_from_contact
#check Water.read_amplitudes
#check APulso.Column.nonlinear
#check APulso.Column.coast
#check Water.column
#check Water.local_coast
-- Water.local_coast takes momenta. The station takes velocities.
-- Water.clock converts seconds to the local time used by evolve.
#check Freeboard.clock
#check Water.Station.evolve
#check Water.Station.surface
#check Water.Station.coast
#check Freeboard.coast
-- Water.Fifth compares the two periodic columns in the final experiment.
#check Water.Fifth.equal_initial
#check Water.Fifth.at_top
#check Water.Fifth.coast
#check Water.Fifth.detected
#check Water.Fifth.pair_profiles
#check Water.Fifth.pair_initial
#check Water.Fifth.pair_layers
#check Water.Fifth.pair_readings
#check Water.Fifth.pair_signs
#check Water.Station.program
#check Water.Station.discounted
#check Water.Station.contrast_bound
#check Water.Stress.halves
#check Water.Stress.cost
#check Water.Stress.swap
#check Water.Stress.swap_eq_iff
#check Water.Stress.layers

-- §2.4. One worn tile
-- The pool comparison and isolated reconstruction are in examples/freeboard/scuff.mjs.
#check Water.Surface.opposed
#check Water.Surface.opposed_eq
#check Water.Surface.opposed_equal
#check Water.Surface.opposed_identifies

-- §2.5. Will a resting cell move?
-- The two taps and the transverse current are measured in examples/freeboard/decision.mjs.
#check Water.Sweep.into_rest
#check Water.Face.normal_eq
#check Water.Face.complete
#check Water.Face.still_iff

-- §2.6. A current one cell away
-- The arrival ticks and threshold crossings are measured in examples/freeboard/arrival.mjs.
#check Water.Arrival.step_injective
#check Water.Arrival.finish_zero_iff
#check Water.Arrival.incoming_zero_iff
#check Water.Arrival.one_face_iff

-- §2.7. Do the currents run together?
-- The two probe paths and the final products are measured in examples/freeboard/crossing.mjs.
#check Water.Crossing.increasing
#check Water.Crossing.span
#check Water.Crossing.top_eq
#check Water.Crossing.control
#check Water.Crossing.changed
#check Water.Crossing.probe
#check Water.Crossing.seven
#check Water.Crossing.predict
#check Water.Crossing.finish

-- §2.8. Does the middle of a white stroke travel with the water?
-- The tip and the extra point are measured in examples/freeboard/traces.mjs.
#check Water.Travel.integrated
#check Water.Travel.sample
#check Water.Surface.along

-- §2.9. Can a push speed up the surface and take energy out?
-- The browser sign test is independently enclosed by certify-strip.mjs.
#check Water.StripDepth.average
#check Water.StripDepth.odd_weight
#check Water.StripDepth.odd_nonzero
#check Water.Strip.flow_deriv
#check Water.Strip.flow_add
#check Water.Strip.unique
#check Water.Strip.energy_deriv
#check Water.Strip.energy_le
#check Water.Strip.positive_depth
#check Water.Strip.normalized_flow
#check Water.Strip.evaluator_error
#check Water.Strip.truncation
#check Water.StripContact.kick_work
#check Water.StripContact.paired_work
#check Water.StripContact.reciprocal
#check Water.StripContact.mode_rotor
#check Water.StripContact.position_log
#check Water.StripContact.position_add
#check Water.StripContact.flow_path

-- §2.10. Did we ever reach the rim?
-- The rational time enclosures and between-sample checks are in rim.py.
#check Water.StripRim.same_kick
#check Water.StripRim.height_derivatives
#check Water.StripDepth.third_tail
#check Water.StripDepth.fourth_tail
#check Water.StripSpeed.odd_coupling
#check Water.StripSpeed.odd_speed
#check Water.StripSpeed.omitted_speeds
#check Water.StripSpeed.feedback_bound
#check Water.StripSpeed.retained_error
#check Water.StripSpeed.elevation_error

-- §2.11. How much leaves now?
#check Water.Wall.characteristic
#check Water.Wall.arrival_eq
#check Water.Wall.trace_iff
#check Water.Wall.solve
#check Water.Wall.compare
#check Water.Wall.residual
#check Water.Wall.reflection_bound
#check Water.Wall.passive
#check Water.Wall.wall_solve
#check Water.Wall.opening
#check Water.Wall.overestimate
#check Water.Wall.power_balance
#check Water.Wall.volume_balance

-- §2.12. What did every finite list miss?
#check Water.WallCutoff.scaled_D_high
#check Water.WallCutoff.full_high
#check Water.WallCutoff.cutoff_high
#check Water.WallCutoff.cutoff_bound
#check Water.WallCutoff.full_low
#check Water.WallCutoff.cutoff_low
#check Water.WallOpening.wall_iff
#check Water.WallOpening.diagnostic
#check Water.WallOpening.Launch.leading
#check Water.WallOpening.Launch.diagnostic_limit
#check Water.WallOpening.Launch.contrast_limit
#check Water.WallOpening.Launch.quadratic
#check Water.WallOpening.Launch.diagnostic_rate
#check Water.WallOpening.Launch.cubic

-- §2.13. When does a release come back?
-- The positive measure and its estimates are by hand in examples/freeboard/wall.md.

-- §2.14. Count the water twice
#check Water.WallVolume.transport_deriv
#check Water.WallVolume.pair_volume
#check Water.WallVolume.volume

-- §2.15. What if the release changes sign?
-- The work bound is derived by hand in examples/freeboard/signed-work.md.
#check Water.WallWork.compare
#check Water.WallWork.stability

-- §2.16. What can we carry back to the pool?
-- The scalar solve and both momentum identities apply at given inputs.
-- The choice of incident level and the moving trials are numerical.
#check Water.Wall.wall_solve
#check Water.Spill.refill_momenta

-- §2.17. What we lie about in Freeboard
-- See the measured tip trajectories in examples/freeboard/traces.mjs.
-- The connecting stroke is drawn. The solver transports its tips.

-- §2.18. What we lie about in Waterworks
-- waterworks/impulse_test.js, excursion.ml and contrast.ml compare
-- recorded and responsive continuations, bells and transported dye.
-- Their readings describe particular discrete trials.
