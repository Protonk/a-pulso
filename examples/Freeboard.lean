import Water
import Water.Arrival
import Water.Collision
import Water.Column
import Water.Crossing
import Water.Face
import Water.Fifth
import Water.Mirror
import Water.Reading
import Water.Remap
import Water.Spill
import Water.Station
import Water.Stress
import Water.Strip
import Water.StripContact
import Water.StripDepth
import Water.StripRim
import Water.StripSpeed
import Water.Surface
import Water.Sweep
import Water.Touch
import Water.Torque
import Water.Transit
import Water.Travel
import Water.Unseen
import Water.Wall
import Water.WallCutoff
import Water.WallOpening
import Water.WallVolume
import Water.WallWork

/-! The Freeboard column, station, faces and experiments in §2.

Start with an isolated station reading p = (red.m, red.s) in m/s.
`Freeboard.coast p h rate dt` uses seconds and a positive depth.
`Freeboard.evolve` and `Freeboard.surface` use the local column clock.
For a list of interventions `Freeboard.play` returns the two velocities.
`Water.Station.discounted` gives the corresponding discounted reading.

For the sealed strip use `Water.Strip.flow` and `Water.Strip.flow_add`.
`Water.StripContact.kick_work` and `Water.StripContact.flow_path` use this
same state. This linear experiment has no numerical sweeps or weir.
For the strip with an outlet, `Water.Wall` treats a regular incoming
characteristic and the scalar equation at the discharging end.
`Water.WallCutoff` compares the limiting responses of two formulas.
`Water.WallOpening` reads the difference on approach to first discharge.
`Water.WallVolume` counts the release across reflected paths.
`Water.WallWork` converts a signed work bound into a comparison of two
discharge histories under the same nondecreasing outlet law.

These are exact real identities for parts of the update. Spill volumes,
hoop motion and the paths of the two stroke tips are pool measurements. -/

namespace Freeboard
export Water (clock step)
export Water.Station (Reading Event state saved evolve surface coast play program discounted)
end Freeboard
