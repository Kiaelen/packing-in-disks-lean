module
public import BadgeLinks
@[expose] public section

/-!
# Sparse testing of the three-anchor chart

Only a small fraction of triples pass the price test around the
whole circle. A packed lower-bound check certifies that the supplied
sparse list misses no feasible triple.
-/
namespace ElevenPilot.Badge
open Real Twelve Twelve.Three Mesh Front233
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def probe (i j k : ℕ) (s : Script) : Bool :=
  let w := triple i j k
  !w.possible || done w || cert s (trim w)

def sparsePair (i j : ℕ) (ks : List ℕ) (s : ℕ → Script) : Bool :=
  let x := bounds sheet i j 0
  !proper x ||
    (Packed.except sheet.count (links j) (returns i) (368641-x.l) ks &&
     ks.all (fun k => probe i j k (s k)))

def sparseRow (i : ℕ) (ks : ℕ → List ℕ) (s : ℕ → ℕ → Script) : Bool :=
  each sheet.count (fun j => sparsePair i j (ks j) (s j))

noncomputable section

private theorem circ {x y z : Limits} (h : (close x y z).l ≤ (close x y z).u) :
    x.l+y.l+z.l ≤ 368640 := by
  have hh := (le_max_left x.l _).trans (h.trans (min_le_right _ _))
  omega

theorem sparse_sound {i : ℕ} {ks : ℕ → List ℕ} {s : ℕ → ℕ → Script}
    (hi : i < sheet.count) (ho : sparseRow i ks s = true) : Row i := by
  intro q t u j k a hj hk h
  have d := each_sound ho j hj
  have x := close_proper (Limits.proper h.2.2.2.1)
  have y := close_proper (Limits.proper h.2.2.2.2.1)
  have z := close_proper (Limits.proper h.2.2.2.2.2)
  change proper (bounds sheet i j 0) = true at x
  change proper (bounds sheet j k 0) = true at y
  change proper (Four.middle Front224.prices k i) = true at z
  have h₁ := each_sound (each_sound links_ok _ hj) _ hk
  have h₂ := each_sound (each_sound links_ok _ hk) _ hi
  simp only [validLinks,Bool.and_eq_true,y,z,Bool.not_true,Bool.false_or,decide_eq_true_eq]
    at h₁ h₂
  have bound : Packed.read (links j) k + Packed.read (returns i) k <
      368641-(bounds sheet i j 0).l := by
    rw [h₁.1,h₂.2]
    have p := circ (Limits.proper h.2.2.2.1)
    change (bounds sheet i j 0).l+(bounds sheet j k 0).l+
      (Four.middle Front224.prices k i).l ≤ 368640 at p
    omega
  simp only [sparsePair,x,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at d
  have e := d.2 k (Packed.except_sound d.1 hk bound)
  simp only [probe,Chart.live h,Bool.not_true,Bool.false_or,Bool.or_eq_true] at e
  rcases e with e|e
  · exact done_sound a.hq a.ht a.hu h e
  · exact cert_sound a (trim_sound a h) e

end
end ElevenPilot.Badge
