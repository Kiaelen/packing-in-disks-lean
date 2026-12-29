module

public import Tilt

@[expose] public section
namespace Twelve.TenClass
open Real Rigid TenMeasure TenArc
noncomputable section
set_option maxHeartbeats 1200000

abbrev band := Set.Icc (80657/100000 : ℝ) ((√17-1)/2)

structure Spokes {n : ℕ} (Q : Fin n → Square) (U : Finset (Fin n)) : Prop where
  corners : Corners Q U
  east : ∀ sx : ℝ, |sx|=1 → ∃ j ∈ U, ∃ d ∈ band, center (Q j) = (sx*d,0) ∧ aligned (Q j)
  north : ∀ sy : ℝ, |sy|=1 → ∃ j ∈ U, ∃ d ∈ band, center (Q j) = (0,sy*d) ∧ aligned (Q j)

variable {n : ℕ} {Q : Fin n → Square} {s : ℝ} {U : Finset (Fin n)}

theorem Spokes.rotate (S : Spokes Q U) :
    Spokes (fun i => turn (π/2) (Q i)) U := by
  constructor
  · intro x y hx hy
    obtain ⟨i,hi,hc,ha⟩ := S.corners (-y) x (by rwa [abs_neg]) hx
    exact ⟨i,hi,by simp [center_add_half_pi,hc],aligned_add_half_pi ha⟩
  · intro x hx
    obtain ⟨i,hi,d,hd,hc,ha⟩ := S.north x hx
    exact ⟨i,hi,d,hd,by simp [center_add_half_pi,hc],aligned_add_half_pi ha⟩
  · intro y hy
    obtain ⟨i,hi,d,hd,hc,ha⟩ := S.east (-y) (by rwa [abs_neg])
    exact ⟨i,hi,d,hd,by simp [center_add_half_pi,hc],aligned_add_half_pi ha⟩

lemma band_bounds {d : ℝ} (hd : d ∈ band) : 0 < d ∧ d < 157/100 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  exact ⟨by linarith [hd.1],by nlinarith [hd.2]⟩

/-- Two aligned squares have an axis separation of at least one. -/
theorem aligned_gap (p : Packing Q s) {i j : Fin n} (hij : i ≠ j)
    (ai : aligned (Q i)) (aj : aligned (Q j)) :
    1 ≤ |(center (Q i)).1 - (center (Q j)).1| ∨
    1 ≤ |(center (Q i)).2 - (center (Q j)).2| := by
  by_contra! h
  obtain ⟨hx,hx'⟩ := abs_lt.mp h.1
  obtain ⟨hy,hy'⟩ := abs_lt.mp h.2
  apply p.2 i j hij (((center (Q i)).1 + (center (Q j)).1)/2,
                     ((center (Q i)).2 + (center (Q j)).2)/2)
  · rw [aligned_inside ai]; constructor <;> apply abs_lt.mpr <;> constructor <;> dsimp <;> linarith
  · rw [aligned_inside aj]; constructor <;> apply abs_lt.mpr <;> constructor <;> dsimp <;> linarith

private theorem axis_length (P : Packing Q s) (S : Spokes Q U) {i : Fin n}
    (hi : i ∉ U) (hin : Inner (Q i)) (ay : (center (Q i)).2 = 0) :
    |(center (Q i)).1| < 57/100 := by
  have h := (center_small hin).1
  have lemma1 (x d : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
      (hd : d ∈ band) (ht : 1 ≤ (x-d)^2) : x < 57/100 := by
    have ⟨a,b⟩ := band_bounds hd
    by_contra! hc
    nlinarith [mul_pos (show 0 < 1+(x-d) by linarith) (show 0 < 1-(x-d) by linarith)]
  rcases le_total 0 (center (Q i)).1 with ha|ha
  · obtain ⟨j,hj,d,hd,hc,_⟩ := S.east 1 abs_one
    have hsep := distance P (show i ≠ j by intro e; apply hi; exact e.symm ▸ hj)
    simp only [norm2,hc,one_mul,Prod.fst_sub,Prod.snd_sub,ay,sub_zero] at hsep
    rw [abs_of_nonneg ha] at h ⊢
    exact lemma1 _ d ha h hd (by linarith)
  · obtain ⟨j,hj,d,hd,hc,_⟩ := S.east (-1) (by norm_num)
    have hsep := distance P (show i ≠ j by intro e; apply hi; exact e.symm ▸ hj)
    simp only [norm2,hc,ay,Prod.fst_sub,Prod.snd_sub] at hsep
    rw [abs_of_nonpos ha] at h ⊢
    exact lemma1 _ d (neg_nonneg.mpr ha) h hd (by linarith)

theorem small_cases (P : Packing Q s) (S : Spokes Q U) {i : Fin n}
    (hi : i ∉ U) (hin : Inner (Q i)) :
    (aligned (Q i) ∧ |(center (Q i)).1| < 57/100 ∧ (center (Q i)).2 = 0) ∨
    (aligned (Q i) ∧ (center (Q i)).1 = 0 ∧ |(center (Q i)).2| < 57/100) ∨
    (|(center (Q i)).1| < 3/10 ∧ |(center (Q i)).2| < 3/10) := by
  have no := emptyCorners P S.corners hi
  by_cases a : aligned (Q i)
  · rcases axis hin a no with hx|hy
    · right; left
      have e := axis_length (turn_packing P (π/2)) S.rotate hi
        (show Inner (turn (π/2) (Q i)) from hin) (by simp [center_add_half_pi,hx])
      exact ⟨a,hx,by simpa [center_add_half_pi] using e⟩
    · exact Or.inl ⟨a,axis_length P S hi hin hy,hy⟩
  · exact Or.inr (Or.inr (tilt hin a no))

private theorem tilt_distance {x y u v : ℝ} (hx : |x| < 3/10) (hy : |y| < 3/10)
    (hu : |u| < 57/100) (hv : v = 0) :
    (x-u)^2 + (y-v)^2 < 1 := by
  subst v
  have h1 : |x-u| < 87/100 := by linarith [abs_sub x u]
  nlinarith [sq_abs (x-u),sq_abs y,abs_nonneg (x-u),abs_nonneg y]

private theorem not_both_tilt {x y u v : ℝ} (hx : |x| < 3/10) (hy : |y| < 3/10)
    (hu : |u| < 3/10) (hv : |v| < 3/10) :
    (x-u)^2 + (y-v)^2 < 1 := by
  have h1 : |x-u| < 6/10 := by linarith [abs_sub x u]
  have h2 : |y-v| < 6/10 := by linarith [abs_sub y v]
  nlinarith [sq_abs (x-u),sq_abs (y-v),abs_nonneg (x-u),abs_nonneg (y-v)]

theorem both_straight (P : Packing Q s) (S : Spokes Q U) {i j : Fin n}
    (hi : i ∉ U) (hj : j ∉ U) (hin : Inner (Q i)) (hjn : Inner (Q j)) (hne : i ≠ j) :
    aligned (Q i) := by
  by_contra bad
  obtain ⟨hx,hy⟩ := tilt hin bad (emptyCorners P S.corners hi)
  have sep := distance P hne
  simp only [norm2,Prod.fst_sub,Prod.snd_sub] at sep
  rcases small_cases P S hj hjn with ⟨_,hu,hv⟩|⟨_,hu,hv⟩|⟨hu,hv⟩
  · exact (not_lt.mpr sep) (tilt_distance hx hy hu hv)
  · linarith [tilt_distance hy hx hv hu]
  · exact (not_lt.mpr sep) (not_both_tilt hx hy hu hv)

end
end Twelve.TenClass
