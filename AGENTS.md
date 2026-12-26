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
