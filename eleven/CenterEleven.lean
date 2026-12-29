module
public import RadialGeometry
public import RadialCenterClose
public import RadialCenterAway

@[expose] public section
/-!
# The central quarter disk is empty

A center at distance at most 1/4 forces every other center to distance
at least 3/4. Three weighted circles charge the first square at least
251 and every other square at least 75, exceeding the budget 1000.
-/
namespace ElevenPilot
open Twelve Real Twelve.Rigid
noncomputable section

lemma centerNorm (q : Square) : norm2 (center q) = d2 q := norm_frame _ _

lemma distant {q o : Square} (sep : ∀ p, q.inside p → ¬o.inside p) :
    1 ≤ norm2 (center q - center o) := by
  by_contra! h
  let u := center q
  let v := center o
  let m : Point := ((u.1 + v.1)/2, (u.2 + v.2)/2)
  have hm : norm2 (m - u) < 1/4 ∧ norm2 (m - v) < 1/4 := by
    change norm2 (u - v) < 1 at h
    simp only [m, norm2, Prod.fst_sub, Prod.snd_sub] at h ⊢
    constructor <;> linarith
  exact sep m (inscribed_ball _ _ hm.1) (inscribed_ball _ _ hm.2)

lemma from_close {q o : Square} (sep : ∀ p, q.inside p → ¬o.inside p)
    (hq : d2 q ≤ 1/16) : 9/16 ≤ d2 o := by
  have hd := distant sep
  rw [← centerNorm] at hq ⊢
  generalize center q = u at *
  generalize center o = v at *
  simp only [norm2, Prod.fst_sub, Prod.snd_sub] at hd hq ⊢
  linarith only [hd, hq, sq_nonneg (3*u.1+v.1), sq_nonneg (3*u.2+v.2)]

lemma center_close {q : Square} (hw : q.far ≤ (1107/500)^2)
    (hd : d2 q ≤ 1/16) : 251 ≤ charge schtestCenter q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have h := useRule (k := kCenterClose) CenterClose.proved (q := q)
    (by norm_num [kCenterClose]; linarith)
    hx.1 (by norm_num [kCenterClose]; linarith [d2_nonneg q])
    (by norm_num [kCenterClose]; linarith)
    (by norm_num [kCenterClose]; linarith [xmax_nonneg q])
    (by norm_num [kCenterClose]; linarith [hx.1])
  norm_num [kCenterClose] at h
  exact h

lemma center_away {q : Square} (hw : q.far ≤ (1107/500)^2)
    (hd : 9/16 ≤ d2 q) : 75 ≤ charge schtestCenter q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have h := useRule (k := kCenterAway) CenterAway.proved (q := q)
    (by norm_num [kCenterAway]; linarith)
    hx.1 (by norm_num [kCenterAway]; linarith)
    (by norm_num [kCenterAway]; linarith [hx.2])
    (by norm_num [kCenterAway]; linarith [xmax_nonneg q])
    (by norm_num [kCenterAway]; linarith [hx.1])
  norm_num [kCenterAway] at h
  exact h

theorem empty_quarter {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (i : Fin 11) : 1/16 < d2 (Q i) := by
  classical
  by_contra! hd
  have hw (j) := ((containment (Q j) s).mp (p.1 j)).trans hs
  have ht : total schtestCenter = 1000 := by decide +kernel
  have h : (∑ j : Fin 11, ((if i = j then (176:ℝ) else 0)+75)) ≤
      ∑ j, charge schtestCenter (Q j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      norm_num
      exact center_close (hw i) hd
    · simp only [ite_eq_right hij,zero_add]
      exact center_away (hw j) (from_close (p.2 i j hij) hd)
  have lim := h.trans (budget p schtestCenter)
  rw [Finset.sum_add_distrib,ht] at lim
  norm_num at lim

end
end ElevenPilot
