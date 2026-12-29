module
public import ThreeScene
public import ThreeEdges
public import ThreeCuts

@[expose] public section
namespace Twelve.Three
open Real
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def edgeLookup (i j p : ℕ) : ℕ :=
  if p = 0 then 0 else
    let e := edgeRows (p-1)
    if p ≤ 9618 ∧ src e = i ∧ dst e = j then gap e else 0

theorem edgeLookup_le {q r : Square} {i j : ℕ}
    (hq : Fits (body (rows i)) q) (hr : Fits (body (rows j)) r)
    (ho : q.θ ≤ r.θ) (hd : ∀ p, q.inside p → ¬r.inside p) (p : ℕ) :
    (edgeLookup i j p : ℝ)*unit ≤ r.θ-q.θ := by
  unfold edgeLookup
  split
  · simp [sub_nonneg.mpr ho]
  dsimp only
  split
  · next h =>
    have e := edgeChecked (p-1) (by omega) (by omega)
    unfold edgeOK goodEdge at e
    rw [h.2.1,h.2.2] at e
    exact clearEdge_le e hq hr ho hd
  · simp [sub_nonneg.mpr ho]

def demand (i j m p : ℕ) : ℤ :=
  let a : ℤ := (edgeLookup i j p : ℤ)
  if m=0 then a else max a (upperCut (rows i)-lowerCut (rows j)+((m:ℤ)-1)*1440)

theorem demand_le {q r : Square} {i j m : ℕ}
    (hq : Fits (body (rows i)) q) (hr : Fits (body (rows j)) r)
    (ho : q.θ ≤ r.θ) (hd : ∀ p, q.inside p → ¬r.inside p)
    (hg : Gap q.θ r.θ (upperCut (rows i)*unit) (lowerCut (rows j)*unit) m)
    (p : ℕ) : (demand i j m p : ℝ)*unit ≤ r.θ-q.θ := by
  have he := edgeLookup_le hq hr ho hd p
  unfold demand
  dsimp only
  split
  · simpa only [Int.cast_natCast] using he
  rename_i hm
  have hg := hg.resolve_left hm
  rw [Int.cast_max,max_mul_of_nonneg _ _ unit_pos.le,max_le_iff]
  refine ⟨by simpa only [Int.cast_natCast] using he,?_⟩
  push_cast
  linarith only [hg,angle_unit, congrArg ((m:ℝ) * ·) angle_unit]

def beyondCenter (w : Cell) : Bool :=
  decide (0 ≤ w.a ∧ 0 ≤ w.b ∧ 10000000000 ≤ w.a*w.a+w.b*w.b)

theorem beyondCenter_false {w : Cell} {q : Square}
    (h : beyondCenter w = true) (hq : Fits w q) (e : Small q) : False := by
  simp only [beyondCenter,decide_eq_true_eq] at h
  have ea := pow_le_pow_left₀ (Int.cast_nonneg h.1) hq.1 2
  have eb := pow_le_pow_left₀ (Int.cast_nonneg h.2.1) hq.2.1 2
  have ec := (Int.cast_le (R:=ℝ)).mpr h.2.2
  push_cast at ec
  linarith only [ea,eb,ec,e.2.2.2.2]

def edgeKey (z s : ℕ) : ℕ := (z >>> s) &&& 16383

def terminal (m v : Trip) (z : ℕ) : Bool :=
  beyondCenter (body (rows v.x)) || beyondCenter (body (rows v.y)) ||
  beyondCenter (body (rows v.z)) ||
  (decide (v.x < 2275 ∧ v.y < 2275 ∧ v.z < 2275) &&
   triad (demand v.x v.y m.x (edgeKey z 0))
         (demand v.y v.z m.y (edgeKey z 14))
         (demand v.z v.x m.z (edgeKey z 28))
         (demand v.y v.x (7-m.x) (edgeKey z 42))
         (demand v.z v.y (7-m.y) (edgeKey z 56))
         (demand v.x v.z (7-m.z) (edgeKey z 70)))

theorem terminal_sound {m v : Trip} {z : ℕ}
    (ht : terminal m v z = true) : Closed m v := by
  intro q r s T e hq hr hs
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ((h|h)|h)|⟨⟨hi,hj,hk⟩,ht⟩
  · exact beyondCenter_false h hq e.iq
  · exact beyondCenter_false h hr e.ir
  · exact beyondCenter_false h hs e.isq
  obtain ⟨_,h1⟩ := cutChecked _ (Nat.zero_le _) hi
  obtain ⟨_,h2⟩ := cutChecked _ (Nat.zero_le _) hj
  obtain ⟨_,h3⟩ := cutChecked _ (Nat.zero_le _) hk
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := e.gaps _ _ _ _ _ _
    (holds_of_test hq e.iq.inner e.mq h1)
    (holds_of_test hr e.ir.inner e.mr h2)
    (holds_of_test hs e.isq.inner e.ms h3)
  have hrq : ∀ p, r.inside p → ¬q.inside p := fun p h h' => e.qr p h' h
  have hsr : ∀ p, s.inside p → ¬r.inside p := fun p h h' => e.rs p h' h
  have hqs : ∀ p, q.inside p → ¬s.inside p := fun p h h' => e.sq p h' h
  exact triad_false angle_unit
    (demand_le hq hr e.ab e.qr g1 _)
    (demand_le hr hs e.bc e.rs g2 _)
    (demand_le (r:=lift q) hs hq e.ca (sep_lift e.sq) g3 _)
    (demand_le (r:=lift q) hr hq (e.bc.trans e.ca) (sep_lift hrq) g4 _)
    (demand_le (r:=lift r) hs hr (e.ca.trans (add_le_add_left e.ab _)) (sep_lift hsr) g5 _)
    (demand_le hq hs (e.ab.trans e.bc) hqs g6 _) ht
