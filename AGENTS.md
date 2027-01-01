# Working in a-pulso

We develop a-pulso in the open by default. Unless the user asks to keep
work local, commit the work you have checked and push it to the public
GitHub repository over HTTPS, layering commits on `main`.
See [where to start](README.md#where-to-start) for checks and publication.

## Working in Sol/Luna pairs

For sustained work, form teams of two agents, one Sol and one Luna.
The coordinator trains the pairs, assigns the work and checks the
result as a whole. Astra takes this role in the
[paper plan](paper/PLAN.md#how-to-close-a-section).

Train each pair on a question the repository already answers. Follow
one claim from the paper to its Lean statement and proof, or reproduce
one pool observation and trace it to the update that produces it.
Have one partner explain the result and the other change a premise
and predict what survives. Swap roles. Either partner can lead.

Give each trained pair one unit of work with a question, the inputs
it may use, the files it will change and a way to check its answer.
Keep a short handoff outside the conversation as the work proceeds.
Record the revision, what was checked, what remains uncertain and
the next test someone else could run.

Use judgment about when to change assignments or convene a discussion.

* **Keep a pair on its question** while it has a promising test in
  hand or is still tracing a mechanism.
* **Rotate pairs** when a result is ready for someone else to use,
  or when both partners keep making the same assumption. Exchange
  drafts and stated inputs. Let the incoming pair try the next step
  and challenge a boundary case before hearing the authors' explanation.
* **Bring pairs together** when their conclusions disagree or one
  team's next step depends on a choice the other is making. Have
  each state its evidence and answer the other's objection. Settle
  the question with a derivation or experiment, or record it as open.

Keep fresh [workshop readers](paper/onboarding/workshop.md) separate
from the trained teams. Save their first attempts before offering
help or inviting discussion.

## Two different questions

Did the forced run reach the requested horizon? If it did, what happens
when we turn the force off there? Keep both questions visible. In
`APulso/ForcedValue.lean`, `forcedEndpoint` records attainment separately.
Testing with the constant one detects attainment. Testing with `observable`
also asks for a global unforced future. The zero used in estimates for a
missing endpoint is a convention, never a measurement of its velocity.

## Freeboard

We may invent the appearance of a consequence, provided we do not thereby invent a fact about its history or its future.

When a mark persists, identify what the simulation carries from one
step to the next. For example, two transported tips can be joined by a
stroke. Only the tips have trajectories. Keep that distinction in the
renderer, the experiments and the claims we make about them.

Prefer to put a better supported equation into the ordinary pool. Use
headless Waterworks to isolate its effects and keep controls for comparison. Check
stability and the cost of sustained play. An unfamiliar response, or
one we can hardly see, can be worth keeping for a person to try.

## JavaScript

Keep the pool and its examples in one dialect of
[Idiomatic.js](https://github.com/rwaldron/idiomatic.js/). Use two
spaces, single quotes, semicolons, braces on control flow and a zero
before the decimal point. Start with `const` and keep `let` close to
the change it records. Name things for their roles in the experiment.
Short mathematical names work where the equation is in view.

From the root, `deno fmt --check` and `deno lint` check the JavaScript.
`deno fmt` leaves the generated formulas alone. Check those with
`lake env lean --run examples/EmitWater.lean`. Keep the order of
floating-point operations when a change is meant to affect only style.
