(** A release is a snapshot between ticks, with all contacts detached.
    Time is measured in seconds, lengths in metres and volumes in m³. *)
type water

type sweep = X | Y
type clock = { tick : int; hz : int; first : sweep }

val clock : water -> clock
val escaped : water -> float
val revision : water -> string
val masses : water -> float array option
val same_water : water -> water -> bool

(** A resting surface at tick zero with opposing layer currents. *)
val counterflow : unit -> water

(** Fields and cumulative losses are preserved bit for bit. The worker
    rejects snapshots from a different revision of the pool. *)
val save : string -> water -> unit
val load : string -> water

type preparation =
  | Ready of water
  | Stopped of { requested_tick : int; reached_tick : int }

(** Run the moving hand and hoop from rest at 120 Hz. A budget limits
    the number of whole ticks the experiment is allowed to take. *)
val prepare : ?budget:int -> int -> preparation

type boundary = Sealed | Rim of float
type request

(** [release ~until boundary] starts at the saved clock unless
    [launch] explicitly changes it. [until] is an absolute tick at the
    launch rate. A change of date need not change the next sweep. *)
val release :
  ?launch:clock -> ?budget:int -> ?bottle:Bottle.plan -> until:int -> boundary -> request

(** The cut is shared by all branches. The launch clock can differ
    from the one saved in that cut. [final] is the last reached water,
    even if the requested horizon lies further ahead. *)
type run = private {
  initial : water;
  launch : clock;
  boundary : boundary;
  final : water;
  trace : Instrument.trace;
  dye : Bottle.report option;
}

(** All trials in a batch start independently from the same water.
    Results follow request order. *)
val batch : water -> request list -> run list

(** Volume through the outlets during the requested interval.
    A prefix that stops short has no such total. *)
val spill : run -> float option

(** Ring when the specified layer has crossed the curtain in the given
    direction by strictly more than the setting in litres. Labels [`Plus]
    and [`Minus] follow the curtain axis. Listen in (after, until], by
    default the requested interval. A silent prefix gives [Unknown]. *)
val curtain_bell :
  ?after:float -> ?until:float -> run -> Bottle.layer -> [ `Plus | `Minus ] ->
  float -> Instrument.verdict
