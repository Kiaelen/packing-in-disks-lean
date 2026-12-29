module
public import PulseHigh
@[expose] public section

/-!
## Exhausting the remainder of the strip

Once the cubic reaches .022, the two inner costs have a
quantitative joint lower bound. On each later interval both
claims are tested at the ends, using the secant inequality.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2400000

def derivative (P ρ t : ℝ) :=
  let z := 504/1000+ρ
  lin P ρ-max 0 (quad P ρ)*(z+t)-cub P ρ*(z^2+z*t+t^2)

def height (P ρ t : ℝ) := kh*max 0 (poly P ρ t)
def full (P ρ t : ℝ) := t+height P ρ t
def reduced (P ρ t : ℝ) := t+264/100*height P ρ t-82/100*(77/1000)

structure Tail (P ρ V Q : ℝ) : Prop where
  span : V ≤ Q
  left : 0 ≤ derivative P ρ V
  right : 0 ≤ derivative P ρ Q
  vanishes : poly P ρ Q ≤ 0

structure Segment (P ρ a b x y : ℝ) : Prop where
  curved : 0 ≤ quad P ρ+cub P ρ*(2*a+b)
  first : full P ρ a < x
  last : full P ρ b < x
  start : reduced P ρ a < y
  stop : reduced P ρ b < y

variable {X Y p r v P ρ V Q L G e A B f a b x y : ℝ}

theorem Scene.low_range (s : Scene X Y p r v A B e f)
    (n : Near X Y p r v P ρ) (h : Ends P ρ V L G) (m : Tail P ρ V Q)
    (hv : V ≤ v) : v < Q ∧ X ≤ 522/1000 ∧ 12/100 ≤ Y := by
  have ht : 3/2 ≤ P := by linarith only [n.slab.pl,n.slab.radius]
  have h₀ := (n.positive_width (h.nonneg.trans hv)).trans
    (width_bound ht ρ (h.nonneg.trans hv) n.hi')
  refine ⟨?_,?_,n.highY (h.span.trans hv)⟩
  · by_contra! hd
    have he := decreasing ht (h.nonneg.trans m.span) hd n.limit m.right
    linarith only [he,h₀,m.vanishes,s.x]
  · have he := decreasing ht h.nonneg hv n.limit m.left
    linarith only [he,h₀,vertex ht ρ h.nonneg,h.width]

theorem under_height (P ρ a : ℝ) : rate*poly P ρ a ≤ height P ρ a := by
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) rate_pos.le).trans
    (mul_le_mul_of_nonneg_right (show rate ≤ kh from tighter_rate.2) (le_max_left _ _))

private theorem price_secant {M T G : ℝ} (hp : 3/2 ≤ P)
    (ha : a ≤ v) (hb : v ≤ b) (hc : 0 ≤ quad P ρ+cub P ρ*(2*a+b))
    (hm : 0 ≤ M)
    (hl : a+M*height P ρ a-T < G) (hu : b+M*height P ρ b-T < G) :
    v+M*(rate*poly P ρ v)-T < G := by
  have hl' : a+M*(rate*poly P ρ a)-T < G := by
    linarith only [hl,mul_le_mul_of_nonneg_left (under_height P ρ a) hm]
  have hu' : b+M*(rate*poly P ρ b)-T < G := by
    linarith only [hu,mul_le_mul_of_nonneg_left (under_height P ρ b) hm]
  rcases eq_or_lt_of_le ha with he|he
  · rw [←he];exact hl'
  have hh := secant hp ha hb hc
  have hk := mul_le_mul_of_nonneg_left hh (mul_nonneg hm rate_pos.le)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (ha.trans hb))
  linarith only [hk,mul_le_mul_of_nonneg_left hl'.le (sub_nonneg.mpr hb),
    mul_lt_mul_of_pos_left hu' (sub_pos.mpr he)]

theorem Scene.remaining (s : Scene X Y p r v A B e f)
    (n : Near X Y p r v P ρ) (g : Segment P ρ a b x y)
    (hv : 0 ≤ v) (ha : a ≤ v) (hb : v ≤ b)
    (hx : X ≤ 522/1000) (hy : 12/100 ≤ Y) :
    gain e B v < x ∧ gain e B v - f < y := by
  have ht : 3/2 ≤ P := by linarith only [n.slab.pl,n.slab.radius]
  have h₀ := mul_le_mul_of_nonneg_left ((n.positive_width hv).trans
    (width_bound ht ρ hv n.hi')) rate_pos.le
  constructor
  · have hh := price_secant (M:=1) (T:=0) (G:=x) ht ha hb g.curved (by norm_num)
      (by simpa only [one_mul,sub_zero,full] using g.first)
      (by simpa only [one_mul,sub_zero,full] using g.last)
    linarith only [hh,h₀,s.low hy]
  · have hh := price_secant ht ha hb g.curved (by norm_num : (0:ℝ) ≤ 264/100) g.start g.stop
    unfold gain
    linarith only [hh,h₀,s.extra hx (by linarith only [hy])]

theorem Scene.strip (s : Scene X Y p r v A B e f) (n : Slab p r P ρ)
    (h : Ends P ρ V L G) (m : Tail P ρ V Q)
    (hg : 9/100 ≤ G) (hl : G+rate*(B-1/2) ≤ L) (hw : G ≤ gain e B v)
    (step : ∀ t : ℝ, V ≤ t → t ≤ Q → ∃ a b x y,
      a ≤ t ∧ t ≤ b ∧ Segment P ρ a b x y ∧ (x ≤ gain e B v ∨ y ≤ gain e B v - f)) :
    False := by
  have hi : Near X Y p r v P ρ := ⟨s.toView,n,by linarith only [hg,hw,s.global]⟩
  rcases le_total v V with hv|hv
  · exact (not_lt_of_ge hw) (s.high hi h hg hl hv)
  obtain ⟨hv',hx,hy⟩ := s.low_range hi h m hv
  obtain ⟨a,b,x,y,ha,hb,g,hh⟩ := step v hv hv'.le
  have ht := s.remaining hi g (h.nonneg.trans hv) ha hb hx hy
  rcases hh with hh|hh
  · exact (not_lt_of_ge hh) ht.1
  · exact (not_lt_of_ge hh) ht.2

end
end ElevenPilot.Badge.Pulse
