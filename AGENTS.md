# Working in a-pulso

We develop a-pulso in the open by default. Unless the user asks to keep
work local, commit the work you have checked and push it to the public
GitHub repository over HTTPS, layering commits on `main`.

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
renderer, the toys and the claims we make about them.

Prefer to put a better supported equation into the ordinary pool. Use
the toys to isolate its effects and keep controls for comparison. Check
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
