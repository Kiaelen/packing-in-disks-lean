module
public import PulseRates
@[expose] public section

/-! ## Scalar certificates indexed by the transverse coordinate -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

structure Window where
  P : ℚ
  r : ℚ
  V : ℚ
  Q : ℚ

structure Voucher where
  high : ℤ
  depth : ℕ
  order : ℕ
  top : ℕ
  left : ℕ
  middle : ℕ
  right : ℕ

namespace Window

def one (w : Window) := (2*w.V+w.Q)/3
def two (w : Window) := (w.V+2*w.Q)/3
def limit (G : ℚ) (hi : ℤ) := G+Rates.large*max 0 ((hi:ℚ)/100000-1/2)

def pay (d : Bill) (U : ℤ) (i : ℕ) :=
  min 25000 (d.quote i+8240-max (d.code i) U)

def part (w : Window) (d : Bill) (U : ℤ) (i : ℕ) (a b : ℚ) : Bool :=
  decide (i < d.n) &&
  Rates.segment w.P w.r a b (Rates.lower (d.quote i+8240-d.code i))
    (Rates.lower (d.quote i+8240-U))

def charge (w : Window) (d : Bill) (lo : ℤ) (v : Voucher) : Bool :=
  let U := d.ceiling lo v.depth v.order
  let G := Rates.lower (pay d U v.top)
  decide (v.top < d.n) &&
  decide (9/100 ≤ G) &&
  Rates.ends w.P w.r w.V (limit G v.high) G &&
  w.part d U v.left w.V w.one &&
  w.part d U v.middle w.one w.two &&
  w.part d U v.right w.two w.Q

def covers (w : Window) (d : Bill) : ℤ → List Voucher → Bool
  | lo, [] => decide (65801 ≤ lo)
  | lo, v::vs => w.charge d lo v && w.covers d v.high vs

def approved (w : Window) (d : Bill) (vs : List Voucher) : Bool :=
  Rates.tail w.P w.r w.V w.Q && w.covers d 30000 vs

noncomputable section

variable {w : Window} {d : Bill} {lo hi : ℤ} {v : Voucher} {vs : List Voucher}
    {q t u : Square} {b c : Bool} {h : Ridge q t u b c}

theorem limit_ok (G : ℚ) (hv : 100000*B h ≤ (hi:ℝ)) :
    (G:ℝ)+rate*(B h-1/2) ≤ (limit G hi:ℝ) := by
  unfold limit Rates.large
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  push_cast
  apply add_le_add le_rfl
  have hu : B h-1/2 ≤ (hi:ℝ)/100000-1/2 := by linarith only [hv]
  exact (mul_le_mul_of_nonneg_left (hu.trans (le_max_right _ _)) rate_pos.le).trans
    (mul_le_mul_of_nonneg_right tighter_rate.2 (le_max_left _ _))

def Cut (w : Window) (h : Ridge q t u b c) (z : ℝ) : Prop :=
  ∃ a b x y : ℝ, a ≤ z ∧ z ≤ b ∧ Segment w.P w.r a b x y ∧
    (x ≤ gain (eps h) (B h) (-theta h) ∨ y ≤ gain (eps h) (B h) (-theta h) - F h)

theorem part_ok {j : ℕ} {l r : ℚ} {z : ℝ}
    (hd : d.Valid h) (hl : (lo:ℝ) ≤ 100000*B h)
    (hp : w.part d (d.ceiling lo v.depth v.order) j l r = true)
    (hz : (l:ℝ) ≤ z) (hu : z ≤ (r:ℝ)) : w.Cut h z := by
  rw [part,Bool.and_eq_true,decide_eq_true_eq] at hp
  let U := d.ceiling lo v.depth v.order
  let x := d.quote j+8240-d.code j
  let y := d.quote j+8240-U
  have he : d.accepts lo v.depth v.order j x y = true := by
    unfold Bill.accepts
    exact decide_eq_true ⟨hp.1,by unfold x;omega,by unfold y U;omega⟩
  refine ⟨l,r,Rates.lower x,Rates.lower y,hz,hu,Rates.segment_ok hp.2,?_⟩
  rcases hd.bound hl he with hh|hh
  · left;unfold W at hh;unfold gain
    linarith only [hh,Rates.lower_ok x]
  · right;unfold W at hh;unfold gain
    linarith only [hh,Rates.lower_ok y]

theorem top_ok (hd : d.Valid h) (hl : (lo:ℝ) ≤ 100000*B h) (hi : v.top < d.n) :
    (Rates.lower (pay d (d.ceiling lo v.depth v.order) v.top):ℝ) ≤
      gain (eps h) (B h) (-theta h) := by
  let U := d.ceiling lo v.depth v.order
  let x := pay d U v.top
  have he : d.accepts lo v.depth v.order v.top x x = true := by
    unfold Bill.accepts
    exact decide_eq_true ⟨hi,by unfold x pay;omega,by unfold x pay U;omega⟩
  have hh := hd.simple hl he
  unfold W at hh
  unfold gain
  exact (Rates.lower_ok x).trans (by linarith only [hh])

theorem charge_ok (hd : d.Valid h) (hs : Slab (pivot h).a (pivot h).b w.P w.r)
    (ht : Tail w.P w.r w.V w.Q) (hl : (lo:ℝ) ≤ 100000*B h)
    (hu : 100000*B h ≤ (v.high:ℝ)) (hv : w.charge d lo v = true) : False := by
  simp only [charge,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hv
  have hk := top_ok hd hl h₀
  have hq := Rates.ends_ok h₂
  refine (scene h).strip hs hq ht ?_ (limit_ok _ hu) hk ?_
  · have hm := (Rat.cast_le (K:=ℝ)).mpr h₁
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hm
  intro z hV hQ
  rcases le_total z (w.one:ℝ) with hz|hz
  · exact part_ok hd hl h₃ hV hz
  rcases le_total z (w.two:ℝ) with hz'|hz'
  · exact part_ok hd hl h₄ hz hz'
  · exact part_ok hd hl h₅ hz' hQ

theorem approved_ok (hd : d.Valid h) (hs : Slab (pivot h).a (pivot h).b w.P w.r)
    (ha : w.approved d vs = true) : False := by
  rw [approved,Bool.and_eq_true] at ha
  have ht := Rates.tail_ok ha.1
  have aux (xs : List Voucher) (i : ℤ) (hl : (i:ℝ) ≤ 100000*B h)
      (hm : w.covers d i xs = true) : False := by
    induction xs generalizing i with
    | nil =>
      rw [covers,decide_eq_true_eq] at hm
      have hh : (65801:ℝ) ≤ i := by exact_mod_cast hm
      have hc : B h ≤ 658/1000 := h.axial.bmax
      linarith only [hh,hc,hl]
    | cons j js ih =>
      rw [covers,Bool.and_eq_true] at hm
      rcases le_total (100000*B h) (j.high:ℝ) with h₁|h₁
      · exact charge_ok hd hs ht hl h₁ hm.1
      · exact ih _ h₁ hm.2
  have hx : 3/10 ≤ B h := h.axial.b
  exact aux vs 30000 (by push_cast;linarith only [hx]) ha.2

end
end Window
end ElevenPilot.Badge.Pulse
