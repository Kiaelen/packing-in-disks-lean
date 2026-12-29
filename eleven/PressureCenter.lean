module
public import PressureTree
@[expose] public section

/-!
## The center ray as a second source of angular credit

The first outer center still lies ahead of the preceding inner center
when the normal between their two squares tilts backwards. An outgoing
normal bounds its own deviation from this outer center, independently
of the choice of the incoming normal.
-/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
set_option maxHeartbeats 1500000

/-- Lower bound on the separation between center ray and exit normal.
Heights use scale 10^8 and angles use π/(180·1024). -/
def centerTest (t k : ℤ) : Bool :=
  if -50000000 < t then
    armTest t (min 2880 ((184320-k)/32))
  else decide (0 ≤ k ∧ k ≤ 92160 ∧ -100*(t+50000000) ≤ turnCos k.toNat-10)

def Arch.center (v : Arch) (p k : ℤ) : Bool :=
  Rebate.up (-v.lo) p && centerTest v.neg (v.e+p+k)

def Ledger.rays (D : Ledger) (P : ℕ) (k : ℤ) : Bool :=
  each D.n fun i => (D.leaf i).center (Packed.read P i) k

noncomputable section

private theorem cos_limit {x b : ℝ} (hx : 0 ≤ x) (hb : b ≤ π/2)
    (hc : cos x ≤ cos b) : b ≤ x := by
  by_contra! hn
  have h₀ : b ≤ π := by linarith only [hb,pi_pos]
  exact hc.not_gt (cos_lt_cos_of_nonneg_of_le_pi hx h₀ hn)

theorem center_sound {o : Square} {a w : ℝ} {t k : ℤ}
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hh : Outgoing o a w) (ht : level t ≤ -w)
    (hc : centerTest t k = true) : direction o+tick k ≤ a := by
  unfold centerTest at hc
  split at hc
  · next h =>
      have h₁ : (-50000000:ℝ) < t := by exact_mod_cast h
      have he : -1/2 < -w := by unfold level at ht; linarith only [ht,h₁]
      have hw : (mirror o).far ≤ R^2 := by simpa only [Square.far,mirror,abs_neg] using hf
      have hn : ¬Inner (mirror o) := by simpa [Inner,d2,mirror] using oo
      have ha := arm_sound (norm_mirror ho) hn hw hh.mirror he ht hc
      rw [direction_mirror] at ha
      have hk : 32*(↑(min 2880 ((184320-k)/32):ℤ):ℝ) ≤ 184320-k :=
        by exact_mod_cast (show 32*min 2880 ((184320-k)/32) ≤ 184320-k by omega)
      unfold tick turnUnit
      unfold degrees Twelve.Three.unit at ha
      linarith only [(abs_le.mp ha).2,mul_le_mul_of_nonneg_right hk pi_pos.le]
  · simp only [decide_eq_true_eq] at hc
    obtain ⟨h₁,h₂,h₃⟩ := hc
    have h₄ := (Int.cast_le (R:=ℝ)).mpr h₃
    push_cast at h₄
    have h₅ := (abs_le.mp (turnCos_ok (k:=k.toNat) (by omega))).2
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h₁] at h₅
    have hb : w-1/2 ≤ cos (tick k) := by
      unfold tick level at *
      linarith only [h₄,h₅,ht]
    have hk : tick k ≤ π/2 := by
      have hv := tick_mono h₂
      unfold tick turnUnit at *
      push_cast at hv
      linarith only [hv]
    have hl : 0 ≤ a-direction o := by linarith only [(abs_le.mp hh.lift).2]
    obtain ⟨d,hd,_,he⟩ := normalized_depth ho oo
    have ht' := he (a-π)
    rw [sub_right_comm,cos_sub_pi] at ht'
    have hl' : -floorHeight o (a-π) ≤ w := hh.support
    by_contra! hn
    have hcos := cos_nonneg_of_mem_Icc (show a-direction o ∈ Set.Icc (-(π/2)) (π/2)
      from ⟨by linarith only [hl,pi_pos],by linarith only [hn,hk]⟩)
    have hw : cos (a-direction o) ≤ w-1/2 := by
      linarith only [ht',hl',mul_le_mul_of_nonneg_right hd hcos]
    linarith only [cos_limit hl hk (hw.trans hb),hn]

variable {f : ℝ → ℝ} {target : ℝ} {q o : Square} {a w z : ℝ} {x : Rates}

def Scheme.Entry (S : Scheme f target) (q : Square) (z : ℝ) : Prop :=
  ∀ {o : Square} {a w : ℝ} {x : Rates},
    Normalized o → ¬Inner o → o.far ≤ R^2 → (∀ p, q.inside p → ¬o.inside p) →
    direction q ≤ direction o → Outgoing o a w → S.active w x → q.θ+z+x.one ≤ a

theorem Scheme.center {D : Ledger} {P : ℕ} {k : ℤ}
    (hv : D.verify = true) (hc : D.Cleared D.depth 1 1) (hr : D.rays P k = true)
    (q : Square) :
    (Ledger.scheme hv hc).Entry q (ElevenOuter.beta q.a q.b+tick k) := by
  intro o a w x ho oo hf _ hd he hx
  obtain ⟨i,hi,h⟩ := hx
  have hb := each_sound hr i hi
  rw [Arch.center,Bool.and_eq_true] at hb
  have ht := center_sound ho oo hf he h.neg hb.2
  have hp := Rebate.up_ok hb.1
  rw [Int.cast_neg,neg_div] at hp
  have hph := phase_le (show 0 < R by norm_num [R]) (neg_le_neg h.low)
  have h₁ : x.one-phase R (-w) ≤ tick (D.leaf i).e := h.one
  unfold direction at ht hd
  unfold tick level at *
  push_cast at ht
  linarith only [ht,hp,hph,h₁,hd]

theorem Scheme.entry (S : Scheme f target) (iq : Inner q) (h : Lead f q z) :
    S.Entry q z := by
  intro o a w x ho oo hf hp hd he hx
  obtain ⟨b,u,hi⟩ := starter iq ho oo hp
  obtain ⟨y,_,hy,_⟩ := S.cover u (abs_le.mpr ⟨by linarith only [hi.near],hi.far⟩)
  have h₁ := (S.step ho oo hf hi.enter he hy hx).first hi.near
  linarith only [h₁,h ho oo hf hi hd]

theorem Scheme.share_entry (S : Scheme f target) {t u v : Square}
    (h : Band t q 6) (e : Band u v 6) (he : e.site 0 = h.site 2)
    {b r z y : ℝ} {m : Rates} (ht : Lead f t z) (hu : S.Entry u y)
    (exit : Outgoing (h.site 3) b r) (hm : S.active r m) :
    (t.θ+z+u.θ+y)/2+m.four ≤ b := by
  obtain ⟨a,w,p⟩ := h.split_line 2 3 (by decide)
  obtain ⟨x,_,hx,_⟩ := S.cover w p.height
  have h₁ := S.corner h ht p.exit hx
  have out : Outgoing (e.site 0) a w := by rw [he]; exact p.exit
  have h₂ := hu (e.norm 0) (e.outer 0) (e.far 0) (e.before 0) (e.range 0).1 out hx
  have h₃ := S.step (h.norm 3) (h.outer 3) (h.far 3) p.enter exit hx hm
  linarith only [h₁,h₂,h₃.last]

theorem Scheme.balance_entry (S : Scheme f target) {t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    {z w v r : ℝ} (ht : Lead f t z) (hu : S.Entry u w)
    (hq : S.Entry (mirror (jump q 1)) v) (hr : Lead f (mirror (jump t 1)) r) :
    z+w+v+r+(u.θ-q.θ)+2*target ≤ 6*π := by
  let A : Band t (jump q 1) 6 := h.tqBand hs
  let B : Band u (jump t 1) 6 := h.utBand hs
  obtain ⟨a,k,e⟩ := A.split_line 3 4 (by decide)
  obtain ⟨x,y,hx,hy,hz⟩ := S.cover k e.height
  have left := S.share_entry A B (by rfl) ht hu e.exit hx
  have out : Outgoing (B.reflect.site 3) (π-a) (-k) := e.enter.mirror
  have right := S.share_entry B.reflect A.reflect (by rfl) hr hq out hy
  simp only [mirror,jump,Int.cast_one,one_mul] at right
  linarith only [left,right,hz]

end
end ElevenPilot.Pressure
