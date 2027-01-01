"""Check the implication from the pinned periodic statement in A pulso's Lean.

Read the definitions from an unpacked NavierStokesAndEuler checkout.
No external proof is built or assumed as an axiom. See docs/periodic.md.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REVISION = "f9e8bc5b38b6e212696e8a30e3e91517af887bbd"
FILES = {
    "ProblemStatement": "d2f5cdf24a060acd41011b50492e89058991965e18d2cb797c58d915f95af633",
    "R3/ProblemStatement": "8b0a28b3b93fb8dfcf967d0082a5a2829a5e5f079de6662c846417057b0856d7",
    "PeriodicPaperSupport": "9d54f5705aee058ca01103bae6e0ad34c91abebcc298bd1041457b8a2bdbadb6",
    "PeriodicPaperTheorem": "ca8ff98ef146dbbc136b0837888565385ad035f6e47b606d0bb075156c1ff7b2",
}


def read_sources(checkout):
    sources = {}
    for name, digest in FILES.items():
        path = checkout / "NavierStokes" / (name + ".lean")
        source = path.read_text(encoding="utf-8").rstrip() + "\n"
        if hashlib.sha256(source.encode()).hexdigest() != digest:
            raise SystemExit(f"Unexpected source in {path}. Use revision {REVISION}.")
        sources[name] = source.splitlines()
    return sources


def client(sources):
    # One-based, inclusive. Keep the two residuals in their own namespaces.
    def lines(name, first, last):
        return "\n".join(sources[name][first - 1:last])

    return "\n".join([
        "import APulso.UnitBreakdown",
        "import APulso.ExteriorLoss",
        "noncomputable section",
        lines("ProblemStatement", 24, 96),
        "end NavierStokes.ProblemStatement",
        lines("R3/ProblemStatement", 35, 62),
        "end NavierStokesR3.ProblemStatement",
        "namespace NavierStokes.PeriodicPaper",
        "open ProblemStatement",
        lines("PeriodicPaperSupport", 21, 25),
        lines("PeriodicPaperTheorem", 24, 62),
        lines("PeriodicPaperTheorem", 146, 151),
        "end NavierStokes.PeriodicPaper",
        APPLICATION,
    ])


APPLICATION = """
namespace APulso.UnitPeriod
open NavierStokes.PeriodicPaper

theorem from_candidate {u f : Field} {p : Scalar} {K : Set Space}
    (h : CandidateProperties (c⁻¹ ^ 2) u p f K) : FirstMiss u f := by
  apply breakdown h.velocity_smooth h.pressure_smooth h.force_smooth
    h.velocity_periodic h.pressure_periodic h.force_periodic
    h.support_interior h.velocity_support h.zero_initial_velocity
    h.divergence_free h.navier_stokes
  intro B
  obtain ⟨t,x,ht,_,big⟩ := h.speed_unbounded (|B|+1) (by positivity) 1 zero_lt_one
  exact ⟨t,Ioo_subset_Ico_self ht,x,((le_abs_self B).trans_lt (lt_add_one _)).trans big⟩

theorem from_statement (h : breakdownStatement) : ∃ u f, FirstMiss u f := by
  obtain ⟨u,p,f,K,candidate,_⟩ := h (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr c_pos))
  exact ⟨u,f,from_candidate candidate⟩

#print axioms from_statement

open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows CutFlow Set Filter
open scoped Topology

theorem from_exterior {U F : Field} {P : Scalar} {K : Set Space}
    (candidate : CandidateProperties (c⁻¹ ^ 2) U P F K)
    {a b h m : ℝ} {H : ℝ → ℝ} (field : Exterior (lift U) 1 a b h H)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hm : 0 < m)
    (low : ∀ q ∈ Icc (0:ℝ) (1 / a^2), m ≤ H q) :
    ∃ u g : ℝ → State, Run u g 0 1 ∧
      (∀ t ∈ Ico (0:ℝ) 1, TorusSeries.velocity (u t).val = lift U t) ∧
      ∀ r ∈ Ico (0:ℝ) 1, ∀ D : ℝ → Finset Lattice, ∀ L : ℝ,
        (∀ᶠ t in 𝓝[<] (1:ℝ), (D t).card * Real.sqrt (1-t) ≤ L) →
        limsup (fun t => ((Real.sqrt (1-t) *
          (matchedRate u g r t - ∑ p ∈ D t, matched u g r t p) : ℝ) : EReal))
          (𝓝[<] (1:ℝ)) = ⊤ := by
  obtain ⟨u,g,run,_,same,_⟩ := from_candidate candidate
  exact ⟨u,g,run,same,fun _ hr D _ budget =>
    field.matched_limsup run same ha hb hh hm low hr D budget⟩

#print axioms from_exterior
end APulso.UnitPeriod
end
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help=f"NavierStokesAndEuler at {REVISION}")
    parser.add_argument("--show", action="store_true", help="Print the Lean input without running it.")
    args = parser.parse_args()
    source = client(read_sources(args.checkout))
    if args.show:
        print(source)
        return
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT, input=source, encoding="utf-8", check=True,
    )
    print("Checked the implication from breakdownStatement. The construction is an input.")


if __name__ == "__main__":
    main()
