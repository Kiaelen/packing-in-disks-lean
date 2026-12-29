# Three narrow squares and seven outer squares

The entry point is `ThreeFinal.lean`. It exposes
`Twelve.Three.triple_impossible : Twelve.Three.TripleTest` for the normalized
geometric problem and
`Twelve.Three.threeExcluded : Twelve.TenMeasure.ThreeExcluded` for the packing
problem. These statements cover the three-narrow branch of the ten-square
lower bound. The remaining branches use different arguments.

## Geometric argument

In its own frame each narrow square has nonnegative center coordinates
\(a,b\le 0.80657\), with \(a^2+b^2<1\). The frame angle is \(\theta\).
The eight signed separating-axis tests are proved by eliminating the
coordinates of a hypothetical common interior point. The tests show that
successive frame angles of narrow squares must differ by more than \(20^\circ\).
They also give a sharper lower bound for each ordered pair of center boxes.

Every outer square supplies a marker angle \(t\) on the circle of radius
\(r=\sqrt{1+\sqrt2/2}\). The seven markers have circular separation at least
\(45^\circ\). At a separating direction \(\alpha\) relative to the inner frame,
the inner square has supporting height
\[
 h=a\cos\alpha+b\sin\alpha+
       (|\cos\alpha|+|\sin\alpha|)/2.
\]
The outer wall and both endpoints of the marker arc imply
\(\delta=|t-\theta-\alpha|\le\pi/2\) for
\(-\pi/4\le t-\theta\le3\pi/4\) and
\(-3\pi/4\le\alpha<5\pi/4\).
For every \(0\le d\le\delta\),
\[
 h\le 1.06156,\qquad h\le r\cos(d+\pi/8),\qquad
 h\ge0.896\Longrightarrow
 (h+1)^2\le2.793+\bigl(r\cos(d+\pi/8)\bigr)^2.
\]
The verifier subdivides the possible directions. On each angular slab
it compares a lower bound for \(h\) with the upper bounds resulting from
the minimum angular distance to a proposed marker interval. Excluding
every slab proves that the open interval is free of markers.

The counting argument fixes the phase of each square *before* refining the
center boxes. In degrees the phase is
\[
 \sigma=\max(35,\min(55,45+25(b-a))).
\]
Thus its cut lies between \(35^\circ\) and \(55^\circ\) relative to the frame.
The strict \(20^\circ\) separation keeps these cuts cyclically ordered. For
every refinement the same three marker counts add to seven. Each marker-free
interval \((L,U)\) used in a refinement satisfies \(L\le\sigma<U\).
A weaker pair of bounds with \(U\le\sigma\le L\) also suffices. This case
makes no marker-free claim.

If \(m>0\) markers lie between two successive cuts then the frame-angle gap
from \(i\) to \(j\) is at least \(U_i-L_j+(m-1)45^\circ\).
The complementary arc contains \(7-m\) markers. For each ordered pair
the checker takes the stronger of the marker bound and the separating-axis
bound. A contradiction follows if two complementary lower bounds exceed
\(360^\circ\) in sum, three forward lower bounds exceed \(360^\circ\), or
three reverse lower bounds exceed \(720^\circ\). The count triples reduce
to twelve cases by cyclic symmetry.

## Checking the certificates

All proof obligations are in Lean. Coordinates have denominator \(10^5\),
angles use units of \(\pi/5760\), and the trigonometric enclosure scale is
\(10^8\). The supplied witness tables include 2,275 boxes, 9,618 directed
pair bounds and 75,048 angular slabs. The trees contain 18,847 internal
splits and 18,859 leaves. Twenty leaves fall outside the strict unit disk
for the centers. The other 18,839 use angular inequalities.

The following modules separate the mathematical proof from the data.

| Modules | Role |
| --- | --- |
| `ThreeSat`, `ThreeNormal`, `ThreeBoxes`, `ThreePair` | Separating axes, signed rotations, trigonometric bounds and directed pair tests |
| `ThreeWedge`, `ThreeWindow` | Full angular coverage and phase-dependent marker bounds |
| `ThreeAtlas`, `ThreeBlock`, `ThreeCutBlock` | Packed records and proofs of block verification |
| `ThreeScene`, `ThreeLeaf`, `ThreeTree` | Cyclic reduction, terminal tests and coverage of each split |
| `ThreeTables`, `ThreeEdges`, `ThreeCuts`, `ThreeSearch`, `ThreeFinal` | Witness data, kernel reductions and the final theorems |

The imports include companion modules for markers, wall geometry, angular
tables, real trigonometric inequalities, the fixed phase and the initial
packing reduction. Compiling `ThreeFinal.lean` with its dependencies checks the
whole branch. All numerical reductions use `decide +kernel`.

## Optional witness regeneration

The two generator files only propose witnesses. Floating-point arithmetic
steers the C++ search, so the regenerated search order can depend on the
platform. The Lean proof checks each witness independently and needs
neither generator. To compare the proposed data with the checked-in
payloads, run the following in an empty scratch directory with copies of
`make.cpp` and `genpack.py`.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror make.cpp -o propose
./propose
python -I -B -X utf8 genpack.py
```

The intermediate files are `cells.txt`, `edges.txt` and `tree.txt`. The five
generated Lean files are listed in the final row of the table. The script
checks the expected layout before producing them. Any changed payloads
require a fresh kernel check.
