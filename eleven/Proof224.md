# A proof guide for the two, two, four branch

The entry point is `ElevenPilot.no224` in `Eleven224.lean`. Write
\(R=221386685/10^8\). The hypothesis on `s` is \(s\le R^2\), since the
formal wall constraint uses a squared radius. This result concerns one
cyclic pattern for eleven squares.

## The shared interval

The outer squares \(O_0,\ldots,O_7\) have lifted center angles in cyclic
order. Starting at the inner square \(q\), the two other inner squares
\(t,u\) occur immediately before \(O_2,O_4\), respectively. The two
paths of interest are

\[
 t,\ O_2,O_3,\ O_4,O_5,O_6,O_7,\ q+2\pi
 \qquad\text{and}\qquad
 u,\ O_4,O_5,O_6,O_7,\ O_0+2\pi,O_1+2\pi,\ t+2\pi .
\]

Here \(+2\pi\) changes only the lift. The same four squares occur in both
paths. `BadgeReduction` supplies a convenient choice of faces after a
possible reflection. `BadgeRidge` keeps the actual witnesses and their
identities across paths. This matters when a price is used twice.

## A transfer depending on one signed height

A directed separating line has angle \(a\) and signed height \(r\).
Entering a square means that its minimum projection on the normal
is at least \(r\). Leaving a square means that the maximum projection
is at most \(r\). The lift conditions on the angles are part of
`ElevenTransfer`.

Let \(x\) be a function of the signed height. At a square, a propagated
lower bound has the form \(z+x(r)\le a\) for every possible outgoing
separator. At the next square this separator is incoming. If its outgoing
separator has parameters \((b,s)\), a sufficient rule for propagation is

\[
                    y(s)\le x(r)+b-a .
\]

The proof of this rule is local to a single square. The angular unit of
the stored integers is \(\delta=\pi/(180\cdot1024)\). With
\(\phi(t)=\arcsin((t+1)/R)\), the outgoing functions have the form
\(\phi(-s)-\delta\,c_i\), where \(i\) indexes a height interval.
`PulseRail` and `PulseTracks` check all required comparisons. A single
certified turn bound on a product of intervals can justify several
comparisons at once. Larger products are divided into four subproducts
when necessary.

## Why the first shared square matters

At \(O_4\), propagating from \(u\) takes one step and propagating from \(t\)
takes three. Thus two lower bounds hold on the *same* outgoing separator.
If their base angles are \(z\) and \(z+D-\pi/2\), then for every trial
\(K\) their joint lower bound is at least

\[
 z+\min(0,D-K)+\max\{x_1(s),x_3(s)+K-\pi/2\}.
\]

The inequality follows by bounding each argument of the maximum
separately. `Pulse.blend` is the corresponding lemma in namespace
`ElevenPilot.Badge`. The two remaining steps through \(O_5,O_6\) keep this
information. The other direction runs backwards from \(t+2\pi\) through
the lifts of \(O_1,O_0\).

At the common endpoint let \(o\) be the reflection of \(O_7\).
`PulsePivot` computes the prices from both directions for one box of local
coordinates of \(o\). The reversed box is determined by the original.
The center and orientation of \(o\) therefore remain coupled.

## Two scalar constraints

Let \(A,B\) be the selected axial coordinates of the middle anchor,
\(\kappa=100400\delta\), and \(L=\kappa(A+B-1)\). Write \(e\) for the
angular deviation of the first inner pair and \(F\) for the
nonnegative surplus of the second pair, as defined in `PulseLaw`.
After reflecting the path, write the angle of \(o\) relative to the
first anchor as \(-v\), and put \(W=-v+e+\kappa(B-1/2)\).

For a forward price \(M_j\) at trial \(K_j\) and a reverse price \(T\),
the propagated inequalities give

\[
 W+M_j+\kappa-\pi/2\le\max(K_j,L-F),\qquad
 T+\kappa+L-\pi/2\le W.
\]

An additional reverse price applies when \(B\ge1/2\). If
\(M_j+T+2\kappa-\pi>0\), eliminating \(W\) gives
\(L\le K_j-(M_j+T+2\kappa-\pi)\). This can improve the additional price
and support another deduction. The finite list of trial indices in
`PulsePrice` specifies exactly which deductions to perform.

## Exhausting the pivot coordinates

Near the radial axis the two possible horizontal separating faces
imply a common upper bound. Write \(X,-Y\) for the local coordinates
of the reflected anchor and \(p,r\) for those of \(o\). For \(v\ge0\),
let \(P\) bound the relevant center projection, and let
\(\rho\ge r/p\). The center-angle order and either horizontal separation
give

\[
 X-\tfrac12 \le
 (P-\tfrac{1+\cos v+|\sin v|}{2})(\cos v+\rho\sin v)-\tfrac12 .
\]

`PulseSlab` and `PulseEnvelope` give the sign restrictions and the
corresponding bounds for negative \(v\). `PulseCubic` majorizes the
displayed expression by a cubic. The first interval uses a chord, and
later intervals use secants together with the joint inner surplus.
`PulseEnds` and `PulseLow` reduce the tests to explicit endpoint
comparisons. The strip consists of 219 pivot boxes, with 433 intervals
for \(B\) in total.

Away from the strip the four separating-axis inequalities and center
order suffice in combination with the price bounds. `PulseRest`
checks subdivisions of \((X,Y,v)\) using closed intervals, certified
trigonometric samples and quadratic Bernstein coefficients. There are
139 candidate boxes and 93 additional boxes rejected directly
by the wall, fold or radial constraints. The candidate boxes use 46,959
tree nodes. Endpoints on a subdivision boundary may belong to either
closed child.

## Verification boundary

The numerical search proposes integer tables and subdivision trees.
The Lean declarations reconstruct the bounds from these data by
ordinary kernel reduction. Arbitrary proposed data must pass the same
tests. The proof uses no oracle for the C++ optimizer or the Python
encoder. The four independently assembled results are `PulseAtlas.checked`,
`PulseShade.checked`, `PulseStrip.strip` and `PulseOther.outside` in
`ElevenPilot.Badge.Pulse`. Rebuilding the Lean import closure of
`Eleven224` checks the certificate without regenerating the data.
