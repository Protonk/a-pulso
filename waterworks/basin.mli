(** Square cells with an even number of equal slabs. Slab zero is at
    the surface. Velocities are in m/s and dye in mg per slab. Columns
    and rows increase right and down from the upper left corner. *)
type cell = { h : float; u : float array; v : float array; dye : float array }
type t

(** Copy every initial cell, including its arrays. *)
val make : nx:int -> ny:int -> dx:float -> layers:int -> (int -> int -> cell) -> t
val nx : t -> int
val ny : t -> int
val dx : t -> float
val column : t -> Column.t

(** Live cell, valid until the next step. Use [copy] to branch before
    changing a velocity or adding dye. *)
val cell : t -> int -> int -> cell
val copy : t -> t

(** Volume in m³, dye in mg. Momenta and energies are per water
    density. Potential energy uses height above the flat bed. *)
type inventory = {
  volume : float; px : float; py : float; mg : float;
  kinetic : float; potential : float; min_depth : float
}
val inventory : t -> inventory

(** One internal face with lower index cell (i,j). True for +x normal.
    Volume, transverse impulse per density and dye are signed and
    integrated over the accepted step. *)
type transfer = {
  x_face : bool; i : int; j : int; slab : int;
  volume : float; tangent : float; mg : float
}

(** One nonempty contribution to an equal slab before damping.
    Thickness is in metres. Velocities belong to the provisional donor.
    Dye is just the mass in the overlap. Indices start at zero. *)
type slice = {
  col : int; row : int; donor : int; recipient : int;
  thickness : float; velocity_x : float; velocity_y : float; dye_mg : float
}

(** Wall impulses applied to the water and their moment about (0,0).
    Energies are signed changes. All are per density. *)
type report = {
  dt : float; wall_x : float; wall_y : float; wall_moment : float;
  mix_energy : float; refit_energy : float
}

(** The default skims the surface. [Upper] takes equal amounts
    from all upper slabs. Side numbers are far, right, near, left
    starting at zero. Lane indices increase with x or y. *)
type withdrawal = Surface | Upper
type spill = { side : int; lane : int; volume_out : float; mg_out : float }

(** Accept at most [limit] seconds under the joint Courant bound.
    Walls reflect. Both axes act on the same state before one
    conservative remap. A finite [crest] in metres allows discharge
    after remap and before damping and refit. [send] records m³ and
    mg per actual exit face. Both faces share a corner's donor.
    [mixing i j] defaults to 0.09 times 1.12 squared. Return zero
    to disable damping. [paired] shares each damping factor between
    the two velocities in that cell. It defaults to false.
    The observer receives each internal face
    once per slab, including zero transfers. It must not mutate the water.
    [overlap] receives the actual pieces in remap order, including
    unchanged slabs. [surface i j h] sees the remapped depth in metres
    before any discharge. [speed] can prescribe a single face speed in m/s
    for both axes, checked against the entering water on every step.
    The calls are provisional until [step] returns. If the step raises,
    discard its readings. The water stays at the previous instant. *)
val step :
  ?speed:float -> ?overlap:(slice -> unit) ->
  ?surface:(int -> int -> float -> unit) ->
  ?crest:float -> ?withdrawal:withdrawal -> ?send:(spill -> unit) ->
  ?mixing:(int -> int -> float) -> ?paired:bool -> ?refit:bool -> ?observe:(transfer -> unit) ->
  limit:float -> t -> report
