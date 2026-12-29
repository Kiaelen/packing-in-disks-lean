module
public import RimRay
@[expose] public section

/-! ## A rectangle cover at the endpoints of the long band -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve Twelve.Three StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def start : Cell := ⟨70000,-107000,165700,107000⟩

def absMin (w : Cell) : ℤ := max 0 (max w.b (-w.d))

def limit (u l : ℤ) : Bool :=
  decide (0 ≤ u ∧ 0 ≤ l ∧ 221386685^2 ≤
    (1000*(u+50000))^2+(1000*(l+50000))^2)

def narrow (w : Cell) (x y : ℤ) : Cell :=
  let c := min w.c x
  let d := min c y
  ⟨max w.a (absMin w),max w.b (-d),c,min w.d d⟩

def halfCell (w : Cell) (vertical upper : Bool) (k : ℤ) : Cell :=
  if vertical then (if upper then {w with b:=k} else {w with d:=k})
  else if upper then {w with a:=k} else {w with c:=k}

inductive Tree
  | stop (x y : ℤ)
  | price (x y l h : ℤ)
  | cut (x y : ℤ) (vertical : Bool) (k : ℤ) (a b : Tree)

def accepted (s : Bool) (w : Cell) (l h : ℤ) : Bool :=
  decide (130000 ≤ w.a) &&
  if s then decide (w.c ≤ 163000 ∧ 12000 ≤ w.b ∧ w.d ≤ 77000 ∧ 170000 ≤ w.a+w.b ∧
    64512 ≤ l ∧ h ≤ 97280)
  else decide (-15000 ≤ w.b ∧ w.d ≤ 72000 ∧ 71680 ≤ l ∧ h ≤ 103424)

def admissible (w : Cell) (x y : ℤ) := limit x (absMin w) && limit y w.a

def verify (A : ArrayRates) (d : ℕ) (s : Bool) : Tree → Cell → Bool
  | .stop x y,w =>
    let v := narrow w x y
    admissible w x y && decide (v.c < v.a ∨ v.d < v.b)
  | .price x y l h,w =>
    let v := narrow w x y
    admissible w x y && (decide (h < l) || accepted s v l h) &&
    ray A v (.left s) l d 1 && ray A (reflect v) .right (-16480-h) d 1
  | .cut x y vertical k a b,w =>
    let v := narrow w x y
    admissible w x y && verify A d s a (halfCell v vertical false k) &&
      verify A d s b (halfCell v vertical true k)

noncomputable section

def Window (o : Square) (z : ℝ) (s : Bool) : Prop :=
  13/10 ≤ o.a ∧
  if s then o.a ≤ 163/100 ∧ 12/100 ≤ o.b ∧ o.b ≤ 77/100 ∧ 17/10 ≤ o.a+o.b ∧
    tick 64512 ≤ o.θ-z ∧ o.θ-z ≤ tick 97280
  else -15/100 ≤ o.b ∧ o.b ≤ 72/100 ∧ tick 71680 ≤ o.θ-z ∧ o.θ-z ≤ tick 103424

variable {D T : Ledger} {A : ArrayRates} {P : Tree} {s : Bool} {z : ℝ}
    {o : Square} {x y l h : ℤ} {w : Cell}

theorem initial (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2) :
    Three.Fits start o := by
  have hd : 1 ≤ o.a^2+o.b^2 := not_lt.mp ho
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hn.folded 2
  rw [sq_abs] at h₁
  have h₂ : 7/10 ≤ o.a := by nlinarith only [hd,h₁,hn.large]
  simp only [Square.far,abs_of_pos hn.large,R] at hf
  have h₃ : o.a ≤ 1657/1000 := by nlinarith only [hf,abs_nonneg o.b,sq_nonneg |o.b|]
  have h₄ : |o.b| ≤ 107/100 := by
    have hh := pow_le_pow_left₀ (by positivity) (add_le_add_left hn.folded (1/2)) 2
    nlinarith only [hf,hh,abs_nonneg o.b]
  norm_num [Three.Fits,start]
  repeat' apply And.intro
  all_goals linarith only [h₂,h₃,(abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem limit_sound {a b : ℝ} {k j : ℤ} (hc : limit k j=true)
    (hf : (a+1/2)^2+(b+1/2)^2 ≤ R^2) (hb : (j:ℝ) ≤ 100000*b) :
    100000*a ≤ (k:ℝ) := by
  rw [limit,decide_eq_true_eq] at hc
  have h₁ : (0:ℝ) ≤ k := by exact_mod_cast hc.1
  have h₂ : (0:ℝ) ≤ j := by exact_mod_cast hc.2.1
  have h₃ : (221386685:ℝ)^2 ≤ (1000*((k:ℝ)+50000))^2+(1000*((j:ℝ)+50000))^2 :=
    by exact_mod_cast hc.2.2
  by_contra! hn
  have h₄ := pow_lt_pow_left₀ (show (k:ℝ)+50000 < 100000*(a+1/2) by linarith only [hn])
    (by linarith only [h₁]) (by decide : 2≠0)
  have h₅ := pow_le_pow_left₀ (by linarith only [h₂] : 0 ≤ (j:ℝ)+50000)
    (show (j:ℝ)+50000 ≤ 100000*(b+1/2) by linarith only [hb]) 2
  unfold R at hf
  linarith only [h₃,h₄,h₅,hf]

theorem narrow_fit (hn : Normalized o) (hf : o.far ≤ R^2)
    (hw : Three.Fits w o) (hc : admissible w x y=true) : Three.Fits (narrow w x y) o := by
  rw [admissible,Bool.and_eq_true] at hc
  simp only [Square.far,abs_of_pos hn.large] at hf
  have h₀ : (absMin w:ℝ) ≤ 100000*|o.b| := by
    unfold absMin
    push_cast
    refine max_le (by positivity) (max_le ?_ ?_)
    · linarith only [hw.2.1,le_abs_self o.b]
    · linarith only [hw.2.2.2,neg_le_abs o.b]
  have h₁ : 100000*o.a ≤ ↑(min w.c x:ℤ) := by
    rw [Int.cast_min]
    exact le_min hw.2.2.1 (limit_sound hc.1 hf h₀)
  have h₂ : 100000*|o.b| ≤ ↑(min (min w.c x) y:ℤ) := by
    rw [Int.cast_min]
    rw [add_comm] at hf
    exact le_min (by linarith only [h₁,hn.folded]) (limit_sound hc.2 hf hw.1)
  refine ⟨?_,?_,h₁,?_⟩
  · dsimp only [narrow]
    rw [Int.cast_max]
    exact max_le hw.1 (by linarith only [h₀,hn.folded])
  · dsimp only [narrow]
    rw [Int.cast_max,Int.cast_neg]
    exact max_le hw.2.1 (by linarith only [h₂,neg_le_abs o.b])
  · dsimp only [narrow]
    rw [Int.cast_min]
    exact le_min hw.2.2.2 (by linarith only [h₂,le_abs_self o.b])

theorem half_fit (h : Three.Fits w o) (y : Bool) (k : ℤ) :
    Three.Fits (halfCell w y false k) o ∨ Three.Fits (halfCell w y true k) o := by
  cases y
  · rcases le_total (100000*o.a) (k:ℝ) with e|e
    · exact .inl ⟨h.1,h.2.1,e,h.2.2.2⟩
    · exact .inr ⟨e,h.2⟩
  · rcases le_total (100000*o.b) (k:ℝ) with e|e
    · exact .inl ⟨h.1,h.2.1,h.2.2.1,e⟩
    · exact .inr ⟨h.1,e,h.2.2⟩

theorem accept_sound (hw : Three.Fits w o) (hl : tick l ≤ o.θ-z) (hu : o.θ-z ≤ tick h)
    (hc : accepted s w l h=true) : Window o z s := by
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hx := Int.cast_le (R:=ℝ) |>.mpr hc.1
  push_cast at hx
  refine ⟨by linarith only [hx,hw.1],?_⟩
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hc ⊢
    obtain ⟨_,a,b,c,d⟩ := hc
    have ha := Int.cast_le (R:=ℝ) |>.mpr a
    have hb := Int.cast_le (R:=ℝ) |>.mpr b
    push_cast at ha hb
    exact ⟨by linarith only [ha,hw.2.1],by linarith only [hb,hw.2.2.2],
      (tick_mono c).trans hl,hu.trans (tick_mono d)⟩
  · simp only [↓reduceIte,decide_eq_true_eq] at hc ⊢
    obtain ⟨_,a,b,c,d,e,f⟩ := hc
    have ha := Int.cast_le (R:=ℝ) |>.mpr a
    have hb := Int.cast_le (R:=ℝ) |>.mpr b
    have hc := Int.cast_le (R:=ℝ) |>.mpr c
    have hd := Int.cast_le (R:=ℝ) |>.mpr d
    push_cast at ha hb hc hd
    exact ⟨by linarith only [ha,hw.2.2.1],by linarith only [hb,hw.2.1],
      by linarith only [hc,hw.2.2.2],by linarith only [hd,hw.1,hw.2.1],
      (tick_mono e).trans hl,hu.trans (tick_mono f)⟩

theorem verify_sound (ha : A.valid D T=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2) (he : EndView D T o z s)
    (hw : Three.Fits w o) (hc : verify A D.depth s P w=true) : Window o z s := by
  induction P generalizing w with
  | stop x y =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hp := narrow_fit hn hf hw hc.1
    rcases hc.2 with e|e
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.1.trans hp.2.2.1)))
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.2.1.trans hp.2.2.2)))
  | price x y l h =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨g,a⟩,b⟩,c⟩ := hc
    have hp := narrow_fit hn hf hw g
    have h₁ := lower ha hd hn ho he hp b
    have h₂ := upper ha hd hn ho he hp c
    rcases a with h|h
    · have hm := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
      exact False.elim (hm.not_ge (h₁.trans h₂))
    · exact accept_sound hp h₁ h₂ h
  | cut x y v k _ _ l r =>
    simp only [verify,Bool.and_eq_true] at hc
    rcases half_fit (narrow_fit hn hf hw hc.1.1) v k with h|h
    · exact l h hc.1.2
    · exact r h hc.2

end
end ElevenPilot.Pressure.Rim
