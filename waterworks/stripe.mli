(** Periodic translation in eight rows. All readings use the original
    one-metre rows, with horizontal velocity in units of 0.05 m/s. *)
type pattern = P | Q | R

(** Store only signed totals between cuts, counted from the downstream
    edge of row zero. Positions and totals use units of 1/18 row.
    The endpoints 0 and 18 are implicit. [capture ~cuts:[4;9] P]
    saves three totals. [equal 3] supplies cuts at equal thirds. *)
type record
val equal : int -> int list
val capture : cuts:int list -> pattern -> record
val totals : record -> int list

type exact = { rows18 : int array; a72 : int }

(** Translate by [steps] half-strips (5/18 s apiece). At an available
    cut, return 18 times each row mean and 72 times their alternating
    average. [None] means that a stored parcel straddles the cut. *)
val translate : record -> steps:int -> exact option

type launch = Sine | Visible | Bumps of pattern
type rule = Keep | Rebuild | Half_rows
type flux = Upwind | Diffusive
type sample = { rows : float array; a : float }

(** Translate the complete profile, including detail within a parcel.
    For cuts inside a bump use the smooth primitive
    1 / (1 + exp(1/t - 1/(1-t))) on the open unit interval.
    All clocks below use at least 20 ticks per second. *)
val reference : launch -> hz:int -> ticks:int -> sample

(** [Sine] starts at zero mean in every row. [Visible] advances its
    phase by a quarter cycle. [Keep] and [Rebuild] start with the
    same projection and take the same RK4 step. Rebuild resets the
    slopes after each complete step. [Half_rows] uses twice as many
    cells and central slopes at every stage, including release.
    [Upwind] and [Diffusive] have jump multipliers 1 and 5. *)
val advance : rule -> flux -> launch -> hz:int -> ticks:int -> sample

(** Independent solution of the two alternating mode equations with
    the same reset dates. For [Half_rows] the closed form here covers
    only [Sine] with [Upwind]. *)
val mode : rule -> flux -> launch -> hz:int -> ticks:int -> float

(** Apply the ordinary tangent donor on [divisions] cells per row.
    Both halves are identical at depth 0.102 m and v = 0.20 m/s.
    The requested tick must satisfy the directional speed bound.
    Initialize using the same bump as [reference]. *)
val donor : divisions:int -> launch -> hz:int -> ticks:int -> sample
