module
public import TenDefinition
public import TenMixed

@[expose] public section

/-! ## Equivalence to the absolute center and angle formulation -/
namespace TenDisk
open Real Twelve.Rigid Twelve.TenClass Twelve.TenMeasure
noncomputable section
variable {n : ℕ} {c : Fin n → Pt} {θ : Fin n → ℝ} {R : ℝ}

def tile (c : Fin n → Pt) (θ : Fin n → ℝ) (i : Fin n) : Twelve.Square :=
  ⟨(rotate (θ i) (c i)).1,(rotate (θ i) (c i)).2,θ i⟩

theorem closed_eq (i : Fin n) (d : ℝ) (z : Pt) :
    closed (c i) (θ i) d z ↔ closedAt (tile c θ i) d z := by
  unfold closed
  change |(Twelve.frame (θ i) (z-c i)).1| ≤ _ ∧
    |(Twelve.frame (θ i) (z-c i)).2| ≤ _ ↔ _
  rw [frame_sub]
  rfl

theorem inside_eq (i : Fin n) (d : ℝ) (z : Pt) :
    inside (c i) (θ i) d z ↔ insideAt (tile c θ i) d z := by
  unfold inside
  change |(Twelve.frame (θ i) (z-c i)).1| < _ ∧
    |(Twelve.frame (θ i) (z-c i)).2| < _ ↔ _
  rw [frame_sub]
  rfl

theorem packed :
    Packing c θ (fun _ => 1) R ↔ 0 ≤ R ∧ Twelve.Packing (tile c θ) (R^2) := by
  unfold Packing
  simp only [closed_eq,inside_eq,zero_lt_one,implies_true,true_and]
  rfl

theorem varied {c : Fin 10 → Pt} {θ d : Fin 10 → ℝ} :
    Packing c θ d 1 ↔ Mixed (tile c θ) d := by
  unfold Packing
  simp only [closed_eq,inside_eq,zero_le_one,true_and,one_pow]
  rfl

theorem tile_center (i : Fin n) : center (tile c θ i) = c i := by
  change Twelve.frame (-(θ i)) (Twelve.frame (θ i) (c i)) = c i
  simpa only [neg_neg] using Twelve.frame_inv (-(θ i)) (c i)

theorem recover (Q : Fin n → Twelve.Square) :
    tile (fun i => center (Q i)) (fun i => (Q i).θ) = Q := by
  funext i
  change Twelve.Square.mk (Twelve.frame (Q i).θ (center (Q i))).1
    (Twelve.frame (Q i).θ (center (Q i))).2 (Q i).θ = _
  rw [local_center]

theorem feasible_iff {n : ℕ} {R : ℝ} :
    Feasible n R ↔ 0 ≤ R ∧ ∃ Q : Fin n → Twelve.Square, Twelve.Packing Q (R^2) := by
  constructor
  · rintro ⟨c,θ,h⟩
    exact ⟨(packed.mp h).1,_,(packed.mp h).2⟩
  · rintro ⟨hr,Q,h⟩
    exact ⟨fun i => center (Q i),fun i => (Q i).θ,packed.mpr ⟨hr,by rwa [recover]⟩⟩

theorem sites_eq (p : Parameters) (i : Fin 10) :
    p.sites i = sites p.a p.b p.t p.u p.v p.w i := by fin_cases i <;> rfl

variable {z : Fin 10 → Pt} {a : Fin 10 → ℝ}
theorem family_chart (d : ℝ) :
    Family z a d ↔ ∃ α : ℝ, ∃ p : Parameters, ∃ σ : Equiv.Perm (Fin 10),
      ∀ i, center (turn α (tile z a (σ i))) = (d*(p.sites i).1,d*(p.sites i).2) ∧
        aligned (turn α (tile z a (σ i))) := by
  simp only [Twelve.TenArc.center_turn,tile_center,sites_eq]
  constructor
  · rintro ⟨r,A,B,t,u,v,w,σ,ha,ha',hb,hb',ht,hu,hv,hw,hw',H⟩
    exact ⟨r,⟨A,B,t,u,v,w,ha,ha',hb,hb',ht,hu,hv,hw,hw'⟩,σ,H⟩
  · rintro ⟨r,p,σ,H⟩
    exact ⟨r,p.a,p.b,p.t,p.u,p.v,p.w,σ,p.ha,p.ha',p.hb,p.hb',p.ht,p.htu,p.huv,p.hvw,p.hw,H⟩

theorem family_iff : Family z a 1 ↔ InFamily (tile z a) := by
  rw [family_chart]
  simp only [one_mul,Prod.mk.eta,InFamily]

theorem uniform_iff : Family z a (√2/3) ↔ UniformFamily (tile z a) := family_chart _

theorem at_radius :
    Packing z a (fun _ => 1) (3/√2) ↔ Twelve.Packing (tile z a) (9/2) := by
  rw [packed,and_iff_right (by positivity : (0:ℝ) ≤ 3/√2)]
  rw [show (3/√(2:ℝ))^2 = 9/2 from Ten.facts.2.2.2]

theorem best_min (E : ThreeExcluded) :
    IsGreatest {s : ℝ | ∃ c θ d, Packing (n:=10) c θ d 1 ∧ s = ⨅ i, d i} (√2/3) := by
  constructor
  · obtain ⟨Q,d,h,he⟩ := mixed_attained
    exact ⟨fun i => center (Q i),fun i => (Q i).θ,d,varied.mpr (by rwa [recover]),he⟩
  · rintro s ⟨c,θ,d,h,rfl⟩
    exact mixed_upper E (varied.mp h)

theorem is_min (E : ThreeExcluded) : IsLeast {r : ℝ | Feasible 10 r} (3/√2) := by
  constructor
  · apply feasible_iff.mpr
    rw [show (3/√(2:ℝ))^2 = 9/2 from Ten.facts.2.2.2]
    exact ⟨by positivity,_,ten_attained⟩
  · intro r h
    obtain ⟨hr,Q,hQ⟩ := feasible_iff.mp h
    have h1 := lower_of_three E hQ
    exact le_of_sq_le_sq (by rw [show (3/√(2:ℝ))^2 = 9/2 from Ten.facts.2.2.2]; exact h1) hr

theorem cap : IsGreatest {n : ℕ | Feasible n (3/√2)} 10 := by
  simp only [feasible_iff,and_iff_right (by positivity : (0:ℝ) ≤ 3/√2),
    show (3/√(2:ℝ))^2 = 9/2 from Ten.facts.2.2.2]
  exact exact_capacity

end
end TenDisk
