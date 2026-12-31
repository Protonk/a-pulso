(** All positions in metres. Dye is measured in mg. *)
type layer = Upper | Lower
type disk = { x : float; y : float; radius : float; layer : layer }
type dose =
  | Drop of { disk : disk; tick : int; mg : float }
  | Pour of { disk : disk; from : float; until : float; rate : float }

type axis = X | Y
type curtain = { axis : axis; line : int; start : int; stop : int }
type gate = { face : int; above : float; open_height : float }
type selection = { faces : int list; after : float; until : float }
type plan = private {
  doses : dose list;
  curtain : curtain option;
  gate : gate option;
  settings : (float * float) list option;
  trace : selection option;
}

(** Drops precede a tick. A pour supplies mg/s over an interval in seconds.
    A live gate opens at the next accepted test if the upper concentration
    in mg/L exceeds [above]. [settings] replays dated rim heights instead.
    Use [infinity] for a sealed setting. [trace] selects sends in
    (after, until] for the source calculation on this history. *)
val plan :
  ?doses:dose list -> ?curtain:curtain -> ?gate:gate ->
  ?settings:(float * float) list -> ?trace:selection -> unit -> plan

(** Both directions give positive amounts in litres and mg. *)
type direction = { plus : float; minus : float; dye_plus : float; dye_minus : float }
type crossing = { upper : direction; lower : direction; counterflow : bool }
type reading = {
  time : float;
  crest : float;
  concentration : float option;
  crossing : crossing option;
  recovered : float list;
}

(** Each reading corresponds to one accepted step. [recovered] is in
    send order. Mixing losses are mg²/L. Weights give fractions of
    the water at launch sent to a selection, upper grid first and
    lower second. A stop before the selection ends leaves [None]. *)
type report = {
  plan : plan;
  initial : float;
  offered : float;
  delivered : float;
  retained : float;
  remaining : float;
  escaped : float;
  residual : float;
  horizontal : float;
  exchange : float;
  refill : float;
  readings : reading array;
  weights : float array option;
}

(** Replay these settings on a new run to hold gate decisions fixed. *)
val settings : report -> (float * float) list

(** Worker exchange used by Trial. *)
val encode : plan -> string
val read : in_channel -> Instrument.trace -> plan -> report
