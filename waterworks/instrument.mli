(** Observe a run without changing it. Use seconds, metres and cubic metres. *)
type send = { face : int; volume : float }

(** One accepted pair of sweeps. [rim] holds the depths just before
    discharge in the solver's face order, including both faces of each
    corner. [sends] records the actual releases at that test. *)
type step = { time : float; dt : float; rim : float array; sends : send list }

(** Dates are absolute. [steps] excludes the launch state and stops at
    [reached], even if the requested date lies later. *)
type trace = { start : float; requested : float; reached : float; steps : step array }

(** Reject invalid dates, gaps in the clock, invalid or inconsistent
    depths and malformed or repeated sends with [Invalid_argument].
    Keep the arrays stable during use. *)
val validate : trace -> unit

type verdict = Yes | No | Unknown
type hit = { index : int; at : float; faces : int list }
type peak = { height : float; hits : hit list }

(** Listen for a depth strictly above the setting at any selected face
    in [(after, until]]. Defaults are all 576 faces and the full requested
    interval. Choose at least one face numbered 0 through 575, a finite
    setting and a window within the requested dates. [No] requires a
    complete listening window. A witnessed [Yes] stands even on an
    interrupted run. *)
val bell :
  ?after:float -> ?until:float -> ?faces:int list -> trace -> float -> verdict

(** Audit the recorded prefix. The first accepted step has index 1.
    Return every face over the setting at the first qualifying test.
    [None] alone does not establish completed silence. *)
val first :
  ?after:float -> ?until:float -> ?faces:int list -> trace -> float -> hit option

(** Highest sampled depth and every tied place and date in the recorded
    part of the window. [None] indicates no eligible sample. *)
val peak :
  ?after:float -> ?until:float -> ?faces:int list -> trace -> peak option

(** For a fixed monotone bell, return a ringing and a silent setting
    less than [width] apart (default 0.001 m). Check the endpoints first.
    Return [None] on a missing bracket, an unknown reply or a gap that
    cannot be narrowed further at machine precision. *)
val bisect :
  ?width:float -> low:float -> high:float -> (float -> verdict) ->
  (float * float) option

type ('r, 'a) evidence =
  | Table of ('r * 'a) list
  | Conflict of string * string

(** Can the readings determine the answers on these named histories?
    Supply the list independently of both recorded columns. Missing or
    inconsistent submissions for a listed history raise [Invalid_argument].
    Ignore unrelated histories. Use stable data with structural equality,
    such as a pair of verdicts or a named time bin. *)
val recover :
  histories:string list -> readings:(string * 'r) list ->
  answers:(string * 'a) list -> ('r, 'a) evidence

(** Check a proposed table or pair of witnesses against both columns.
    The table must have exactly one entry per observed reading. *)
val check :
  histories:string list -> readings:(string * 'r) list ->
  answers:(string * 'a) list -> ('r, 'a) evidence -> bool
