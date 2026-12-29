# Eleven squares of independent sizes

The predicate `ElevenRoot.Varied f d r` uses the same poses and wall
condition as `SquareGrid.Packing`. Each square has its own positive side
length \(d_i\). Boundaries may touch and all interiors are disjoint.
Dilation by \(a>0\) acts on the center coordinates of each pose and
preserves its frame. The two results below are in `ElevenMixed`.

Let \(R=t_{25}\) for a certified solution \(t\) of the contact equations
with the specified enclosure. Assuming the unit-square minimum is \(R\),
`varied_capacity` proves

\[
  \max\{\min_i d_i : (f,d) \text{ is feasible in the unit disk}\} = 1/R.
\]

Indeed, scale any such arrangement by the reciprocal of its shortest side
and shrink each resulting square concentrically to side one. Its disk has
radius at least \(R\). Conversely the optimal unit squares, rescaled by
\(1/R\), attain the bound.

Assuming the unit-square classification at radius \(R\),
`varied_extremal` proves an equivalence. Feasibility in the unit disk with
minimum side \(1/R\) holds precisely when **all** sides equal \(1/R\) and
dilating the poses by \(R\) gives a member of the classified family.
That family includes the full allowed vertical interval for the seventh
square and permits every rotation, reflection and relabelling.

For the forward implication, rescale by \(R\) and shrink to unit sides.
In the frame furnished by the classification, move each unit square
horizontally by

\[
   x_i=\min\{ (R d_{\sigma(i)} - 1)/2,\ 1/32\}.
\]

An originally enlarged square absorbs this displacement. To see this
without assuming identical frame choices, undo the translation of an
interior point and use the equivalence of open sets in the classification.
Returning the translation vector to the original frame preserves its
length. Its projections onto both square axes have absolute value at
most \(x_i\), so the translated point lies strictly inside the original
larger square. This proves disjointness and the wall bound for open
interiors. The latter extends to the boundaries by continuity.
Now `LocalEleven.rigidity` forces \(x_i=0\) for every \(i\), including
the vertically movable site. Thus every original side is \(1/R\).
The reverse direction is uniform scaling of the classified unit packing.
