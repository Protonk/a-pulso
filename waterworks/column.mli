(** Equal slabs from the surface to the bed. Velocities are slab averages
    in m/s. The depth coordinate runs from 0 to pi/2. *)
type t
type contact = Halves | Cosine

(** An even number of slabs, at least two. *)
val make : int -> t
val count : t -> int

(** Integrate a sum of cosine modes over each slab. Each pair is an odd
    positive frequency and its signed amplitude. The preparation may
    contain modes too fine for the subsequent evolution. *)
val prepare : t -> (int * float) list -> float array

(** Original mean and half-difference of upper and lower velocities. *)
val moments : t -> float array -> float * float

(** Mean kinetic energy per unit mass in this velocity component. *)
val energy : t -> float array -> float

(** Advance the retained odd modes in place for a nonnegative local
    damping time, i.e. mixing coefficient times seconds / depth squared. *)
val damp : t -> time:float -> float array -> unit

(** Damp the two distinct velocity arrays of one column in place.
    Each odd mode shares its decay factor at this local time. *)
val damp_pair : t -> time:float -> float array -> float array -> unit

(** Reconstruct from the two halves in place. Return the signed change
    in kinetic energy per unit mass from that operation alone. *)
val refit : t -> float array -> float

(** Use identical weights to read and push. [Halves] uses Freeboard's
    contact, [Cosine] the slab averages of (pi/2) cos(z). [norm] is the
    mean of the squared weights. [push] adds the given mean velocity
    increment in place and returns the signed work per unit mass. *)
val read : t -> contact -> float array -> float
val norm : t -> contact -> float
val push : t -> contact -> change:float -> float array -> float
