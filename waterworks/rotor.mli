(** One interval with the default eight-bead hoop at (5,2.5) m,
    radius 1.75 m, angle zero, centred over the 10 m by 5 m basin.
    Cells must be no wider than 0.24 m. Supply the initial angular
    velocity in free mode or a held speed in [-2,2] in driven mode.
    Speeds are in rad/s. A held speed of zero locks the hoop. *)
type drive = Free of float | Driven of float
type reading = {
  omega : float;
  water_work : float;
  shaft_work : float;
  angular_impulse : float;
}

(** Change the water velocities in place. Read the final speed, work
    on the water, shaft work and angular impulse applied to the water
    about the axle, with all work and impulse per water density. *)
val couple : Basin.t -> contact:Column.contact -> dt:float -> drive -> reading
