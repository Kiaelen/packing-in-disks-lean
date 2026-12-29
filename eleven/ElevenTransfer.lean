module
public import ElevenLines
@[expose] public section

/-!
## Transfer of signed normal angles at a square

Given an incoming height t and a negated outgoing height w, an angular
bound uses local coordinates for just one square. The two normals may
be supplied by independent separating-axis witnesses.
-/
namespace ElevenPilot
open Twelve ElevenOuter Real
noncomputable section

def turnUnit : ℝ := π/(180*1024)
theorem turnUnit_pos : 0 < turnUnit := by unfold turnUnit; positivity

def TurnBound (R t w lo : ℝ) : Prop :=
  ∀ {x y α γ : ℝ}, |y| ≤ x → 1 ≤ x^2+y^2 →
    (x+1/2)^2+(|y|+1/2)^2 ≤ R^2 →
    |α-beta x y| ≤ π → |γ+beta x y| ≤ π →
    t ≤ support x y α → w ≤ support x (-y) γ → lo ≤ π-α-γ

theorem TurnBound.weaken {R t w lo t' w' lo' : ℝ} (h : TurnBound R t w lo)
    (ht : t ≤ t') (hw : w ≤ w') (hl : lo' ≤ lo) : TurnBound R t' w' lo' :=
  fun {_ _ _ _} hxy hn hr ha hg h₁ h₂ =>
    hl.trans (h hxy hn hr ha hg (ht.trans h₁) (hw.trans h₂))

theorem TurnBound.swap {R t w lo : ℝ} (h : TurnBound R t w lo) :
    TurnBound R w t lo := by
  intro x y a g hxy hn hr ha hg h₁ h₂
  have hc := h (x:=x) (y:=-y) (α:=g) (γ:=a)
    (by rwa [abs_neg]) (by rwa [neg_sq]) (by rwa [abs_neg])
    (by rwa [beta_neg,sub_neg_eq_add]) (by rwa [beta_neg,←sub_eq_add_neg])
    h₂ (by rwa [neg_neg])
  linarith only [hc]

structure Incoming (q : Square) (a t : ℝ) : Prop where
  support : t ≤ floorHeight q a
  lift : |a-direction q| ≤ π

structure Outgoing (q : Square) (a t : ℝ) : Prop where
  support : roofHeight q a ≤ t
  lift : |direction q+π-a| ≤ π

theorem Divider.enter {q o : Square} {a t : ℝ} (h : Divider q o a t) : Incoming o a t :=
  ⟨h.right,h.incoming⟩
theorem Divider.exit {q o : Square} {a t : ℝ} (h : Divider q o a t) : Outgoing q a t :=
  ⟨h.left,h.outgoing⟩
theorem Starter.enter {q o : Square} {a t : ℝ} (h : Starter q o a t) : Incoming o a t :=
  ⟨h.right,h.incoming⟩

theorem Outgoing.mirror {q : Square} {a t : ℝ} (h : Outgoing q a t) :
    Incoming (ElevenPilot.mirror q) (π-a) (-t) := by
  refine ⟨?_,?_⟩
  · rw [show π-a = -(a-π) by ring,floor_mirror,←neg_le_neg_iff]
    simpa only [neg_neg] using (show -floorHeight q (a-π) ≤ t from h.support)
  · rw [direction_mirror,show π-a- -direction q=direction q+π-a by ring]
    exact h.lift

theorem Incoming.mirror {q : Square} {a t : ℝ} (h : Incoming q a t) :
    Outgoing (ElevenPilot.mirror q) (π-a) (-t) := by
  refine ⟨?_,?_⟩
  · rw [roofHeight,show π-a-π = -a by ring,floor_mirror,neg_le_neg_iff]
    exact h.support
  · rw [direction_mirror,show -direction q+π-(π-a) = a-direction q by ring]
    exact h.lift

theorem TurnBound.apply {q : Square} {a b t w u v R lo : ℝ}
    (h : TurnBound R t w lo) (hq : Normalized q) (oq : ¬Inner q)
    (hf : q.far ≤ R^2) (hi : Incoming q a u) (ho : Outgoing q b v)
    (ht : t ≤ u) (hw : w ≤ -v) : a+lo ≤ b := by
  have hm := ho.mirror
  have hc := h (x:=q.a) (y:=q.b) (α:=a-q.θ) (γ:=π-b- -q.θ)
    hq.folded (le_of_not_gt oq) (by simpa only [Square.far,abs_of_pos hq.large] using hf)
    (by rw [sub_sub]; exact (show |a-direction q| ≤ π from hi.lift))
    (by rw [show π-b- -q.θ+beta q.a q.b=direction q+π-b by unfold direction; ring]; exact ho.lift)
    (ht.trans hi.support) (hw.trans hm.support)
  linarith only [hc]

end
end ElevenPilot
