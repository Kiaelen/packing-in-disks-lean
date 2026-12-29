module
public import TurnChart
public import ElevenOuterGap
@[expose] public section

/-!
# Reflections and two-sided angular bounds at the third anchor

Each path remembers representatives for its lifts on the real line.
After reflection the two endpoint offsets exchange roles. No ordering
hypothesis on ties is needed in the reflected picture.
-/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three StarterPanel Mesh
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Path (q t : Square) (n : ℕ) (d f b : ℝ) where
  x : Square
  y : Square
  h : Band x y n
  qx : q.a=x.a ∧ q.b=x.b
  ty : t.a=y.a ∧ t.b=y.b
  nx : Normalized x
  ny : Normalized y
  sep : ∀ p, x.inside p → ¬ y.inside p
  gap : y.θ-x.θ=d
  left : ∀ i, x.θ+f ≤ direction (h.site i)
  right : ∀ i, direction (h.site i)+b ≤ y.θ

variable {q t u : Square} {n : ℕ} {d f b : ℝ}

def Path.flip (a : Path q t n d f b) : Path (mirror t) (mirror q) n d b f where
  x := mirror a.y
  y := mirror a.x
  h := a.h.reflect
  qx := ⟨a.ty.1,congrArg Neg.neg a.ty.2⟩
  ty := ⟨a.qx.1,congrArg Neg.neg a.qx.2⟩
  nx := norm_mirror a.ny
  ny := norm_mirror a.nx
  sep := sep_mirror (fun p ht hq => a.sep p hq ht)
  gap := by simp only [mirror,neg_sub_neg,a.gap]
  left := by
    intro i
    change -a.y.θ+b ≤ direction (mirror (a.h.site _))
    rw [direction_mirror]
    linarith only [a.right (Fin.rev i)]
  right := by
    intro i
    change direction (mirror (a.h.site _))+f ≤ -a.x.θ
    rw [direction_mirror]
    linarith only [a.left (Fin.rev i)]

def Path.adjust {q' t' : Square} {d' : ℝ} (a : Path q t n d f b)
    (hq : q'.a=q.a ∧ q'.b=q.b) (ht : t'.a=t.a ∧ t'.b=t.b) (he : d=d') :
    Path q' t' n d' f b :=
  ⟨a.x,a.y,a.h,⟨hq.1.trans a.qx.1,hq.2.trans a.qx.2⟩,
   ⟨ht.1.trans a.ty.1,ht.2.trans a.ty.2⟩,a.nx,a.ny,a.sep,a.gap.trans he,a.left,a.right⟩

def base := -(π/4)

theorem base_eq : degrees (-1440) = base := by rw [degrees_neg,eighth]; rfl

theorem base_left (a : Band q t n) (hq : Normalized q) (i : Fin n) :
    q.θ+base ≤ direction (a.site i) :=
  (add_le_add_right (beta_limit hq).1 _).trans (a.range i).1

theorem base_right (a : Band q t n) (ht : Normalized t) (i : Fin n) :
    direction (a.site i)+base ≤ t.θ := by
  have hr := (a.range i).2
  unfold direction at hr
  unfold direction base
  linarith only [hr,(beta_limit ht).2]

structure Frame (q t u : Square) (f b : ℝ) where
  hq : InnerBounds q
  ht : InnerBounds t
  hu : InnerBounds u
  qt : Path q t 2 (t.θ-q.θ) base base
  tq : Path t q 6 (2*π-(t.θ-q.θ)) base base
  tu : Path t u 3 (u.θ-t.θ) base b
  ut : Path u t 5 (2*π-(u.θ-t.θ)) f base
  uq : Path u q 3 (q.θ+2*π-u.θ) f base
  qu : Path q u 5 (2*π-(q.θ+2*π-u.θ)) base b
  span : degrees 1197 ≤ f+b
  flo : base ≤ f
  blo : base ≤ b

theorem bounds_mirror (h : InnerBounds q) : InnerBounds (mirror q) := by
  refine ⟨h.low,h.high,?_,?_,?_,?_⟩
  · simpa only [mirror,abs_neg] using h.folded
  · simpa only [mirror,abs_neg] using h.height
  · simpa only [mirror,d2,neg_sq] using h.norm
  · simpa only [mirror,abs_neg] using h.roof

def Frame.flip (a : Frame q t u f b) :
    Frame (mirror t) (mirror q) (jump (mirror u) 1) b f where
  hq := bounds_mirror a.ht
  ht := bounds_mirror a.hq
  hu := by
    have h := bounds_mirror a.hu
    exact ⟨h.low,h.high,h.folded,h.height,h.norm,h.roof⟩
  qt := a.qt.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror]; ring)
  tq := a.tq.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror]; ring)
  tu := a.uq.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror,jump]; ring)
  ut := a.qu.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror,jump]; ring)
  uq := a.tu.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror,jump]; ring)
  qu := a.ut.flip.adjust ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by simp [mirror,jump]; ring)
  span := by rw [add_comm]; exact a.span
  flo := a.blo
  blo := a.flo

variable {O : Fin 8 → Square} {s : ℝ}

def frameOf (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    Frame q t u (direction (O 5)-u.θ) (u.θ-direction (O 4)) := by
  have hq := h.cycle.1.left
  have ht := h.cycle.1.right
  have hu := h.cycle.2.1.right
  have qt := h.cycle.1.separated
  have tu := h.cycle.2.1.separated
  have uq := h.cycle.2.2.separated
  have tq : ∀ p, t.inside p → ¬ (jump q 1).inside p :=
    fun p a b => qt p ((jump_inside _ _ _).mp b) a
  have ut : ∀ p, u.inside p → ¬ (jump t 1).inside p :=
    fun p a b => tu p ((jump_inside _ _ _).mp b) a
  have qu : ∀ p, q.inside p → ¬ u.inside p :=
    fun p a b => uq p b ((jump_inside _ _ _).mpr a)
  have hx := h.bounds hs
  have h₁ : direction (ThreeCore.winding O 4)=direction (O 4) := by
    rw [ThreeCore.winding_angle,ite_eq_left (by decide),add_zero]; rfl
  have h₂ : direction (ThreeCore.winding O 5)=direction (O 5) := by
    rw [ThreeCore.winding_angle,ite_eq_left (by decide),add_zero]; rfl
  refine ⟨hx.1,hx.2.1,hx.2.2,
    ⟨q,t,h.qtBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hq,ht,qt,rfl,
      base_left _ hq,base_right _ ht⟩,
    ⟨t,jump q 1,h.tqBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,ht,hq.jump 1,tq,by simp [jump]; ring,
      base_left _ ht,base_right _ (hq.jump 1)⟩,
    ⟨t,u,h.tuBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,ht,hu,tu,rfl,base_left _ ht,?_⟩,
    ⟨u,jump t 1,h.utBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hu,ht.jump 1,ut,by simp [jump]; ring,
      ?_,base_right _ (ht.jump 1)⟩,
    ⟨u,jump q 1,h.uqBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hu,hq.jump 1,uq,
      by simp [jump],?_,base_right _ (hq.jump 1)⟩,
    ⟨q,u,h.quBand hs,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hq,hu,qu,by ring,base_left _ hq,?_⟩,
    ?_,?_,?_⟩
  · intro i
    change direction (ThreeCore.winding O (2+i.val))+_ ≤ _
    linarith only [h₁,h.wind_order (i:=2+i.val) (j:=4) (by omega) (by decide)]
  · intro i
    change _ ≤ direction (ThreeCore.winding O (5+i.val))
    linarith only [h₂,h.wind_order (i:=5) (j:=5+i.val) (by omega) (by omega)]
  · intro i
    change _ ≤ direction (ThreeCore.winding O (5+i.val))
    linarith only [h₂,h.wind_order (i:=5) (j:=5+i.val) (by omega) (by omega)]
  · intro i
    change direction (ThreeCore.winding O (0+i.val))+_ ≤ _
    linarith only [h₁,h.wind_order (i:=0+i.val) (j:=4) (by omega) (by decide)]
  · have d := outer_gap (h.norm 4) (h.norm 5) (h.outer 4) (h.outer 5)
      (h.sep 4 5 (by decide)) (h.ordered (by decide))
    norm_num [degrees,unit]
    linarith only [d,pi_pos]
  · have h5 : direction u ≤ direction (O 5) := not_lt.mp
      (fun k => by have := (h.beforeU 5).mp k; omega)
    unfold direction at h5 ⊢
    linarith only [h5,(beta_limit hu).1,show base = -(π/4) by rfl]
  · have h4 := (h.beforeU 4).mpr (by decide)
    unfold direction at h4 ⊢
    linarith only [h4,(beta_limit hu).2,show base = -(π/4) by rfl]

end
end ElevenPilot.Short
