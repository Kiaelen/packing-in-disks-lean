module
public import PulseAssemble
public import ElevenSeed
@[expose] public section

/-!
# Reading the arrival bounds at a fixed outer square

The covered squares have normalized local coordinates. The first two
lanes are for the square and the remaining lanes for its reflection.
Each shadow value is a lower bound on the corresponding height
potential throughout a node. Intervals may overlap at their ends.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure Pressure.Ledger StarterPanel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def lane (i : ℕ) := if i = 0 then 1 else if i = 1 then 4 else 2+2*i

structure Shadow where
  get : ℕ → ℕ
  base : ℕ → ℤ

namespace Shadow
def check (S : Shadow) (D : Rail) (n i : ℕ) : Bool :=
  let p := i+1
  if p < D.size then
    Packed.dom (n+2) (S.get p) (S.get (2*p)) &&
    Packed.dom (n+2) (S.get p) (S.get (2*p+1))
  else
    Rebate.down (D.get p).neg (S.base p) &&
    each (n+2) fun j => decide (Packed.read (S.get p) j + Packed.read (D.get p).exit (lane j)
      ≤ S.base p)

def verify (S : Shadow) (D : Rail) (n : ℕ) : Bool := each (2*D.size-1) (S.check D n)

def guard (S : Shadow) (D : Rail) (n d i : ℕ) : Prop :=
  testRange (fun k => decide (2*D.size-1 ≤ k) || S.check D n k) d i = true

def screen (S : Shadow) (D : Rail) (n : ℕ) (w : Cell) (target i : ℕ) (cut : ℤ) : Bool :=
  Packed.check (n+2) (S.get i) target (32*cut) &&
    (decide (5760 ≤ cut) || exclude w (D.get i).lo cut 5760)

def trace (S : Shadow) (D : Rail) (n : ℕ) (w : Cell) (target : ℕ) (page : ℕ → ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0,i,p => S.screen D n w target i ((page p:ℤ)-5760)
  | d+1,i,p =>
    let z := page p
    if z < 11521 then S.screen D n w target i ((z:ℤ)-5760)
    else
      let k := z-11521
      S.trace D n w target page d (2*i) k &&
        S.trace D n w target page d (2*i+1) (k+1)

variable {S : Shadow} {D : Rail} {n d i j m p target : ℕ} {w : Cell}

theorem guard.split (a : S.guard D n d i) (b : S.guard D n d (i+2^d)) :
    S.guard D n (d+1) i := by
  rw [guard,testRange,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem node (hs : S.verify D n = true) (hi : 0 < i) (hu : i < 2*D.size) :
    S.check D n (i-1) = true := each_sound hs _ (by omega)

theorem descend (hs : S.verify D n = true) (hi : 0 < i) (he : Descend d i j)
    (hj : j < 2*D.size) (hm : m < n+2) :
    i ≤ j ∧ Packed.read (S.get i) m ≤ Packed.read (S.get j) m := by
  induction d generalizing i with
  | zero => rw [Descend] at he;rw [he];exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    rw [Descend] at he
    rcases he with a|b
    · obtain ⟨h₀,h₁⟩ := ih (by omega : 0 < 2*i) a
      have ht := node hs hi (by omega)
      simp only [check,Nat.sub_add_cancel hi,ite_eq_left (show i<D.size by omega),
        Bool.and_eq_true] at ht
      exact ⟨by omega,(Packed.dom_sound ht.1 m hm).trans h₁⟩
    · obtain ⟨h₀,h₁⟩ := ih (by omega : 0 < 2*i+1) b
      have ht := node hs hi (by omega)
      simp only [check,Nat.sub_add_cancel hi,ite_eq_left (show i<D.size by omega),
        Bool.and_eq_true] at ht
      exact ⟨by omega,(Packed.dom_sound ht.2 m hm).trans h₁⟩

noncomputable section
variable {o : Square} {a r : ℝ}

def back (o : Square) : Square := ⟨-o.a,-o.b,o.θ⟩

theorem amplitude (ho : Normalized o) (oo : ¬Inner o) (ha : Incoming o a r)
    (hr : |r| ≤ 1157/1000) : |a-o.θ| ≤ π := by
  obtain ⟨d,hd,_,hp⟩ := normalized_depth ho oo
  have hk : |a-direction o| ≤ π-π/4 := by
    by_contra! h
    have hh := cos_le_cos_of_nonneg_of_le_pi (by linarith only [pi_pos] : 0 ≤ π-π/4)
      ha.lift h.le
    rw [cos_pi_sub,cos_pi_div_four,cos_abs] at hh
    have h₀ : 14/10 ≤ √2 := by
      nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
    linarith only [hp a,ha.support,(abs_le.mp hr).1,hd,
      mul_le_mul_of_nonneg_left (show cos (a-direction o) ≤ -(7/10) by linarith only [hh,h₀])
        (show 0 ≤ d by linarith only [hd])]
  obtain ⟨hl,hu⟩ := ElevenOuter.beta_bounds ho.folded (le_of_not_gt oo)
  unfold direction at hk
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hk).1,hl],
    by linarith only [(abs_le.mp hk).2,hu]⟩

theorem value (hv : D.verify = true) (hs : S.verify D n = true)
    (hr : |r| ≤ 1157/1000) (hm : m < n+2) :
    tick (Packed.read (S.get (D.size+D.pick r)) m) ≤ D.weight (lane m) r := by
  have hf := Rail.picked hv hr
  have hl : D.pick r < D.size := hf.1
  have ht := node hs (i:=D.size+D.pick r) (by omega) (by omega)
  simp only [check,Nat.sub_add_cancel (show 0 < D.size+D.pick r by omega),
    ite_eq_right (show ¬D.size+D.pick r<D.size by omega),Bool.and_eq_true] at ht
  have hp := Rebate.down_ok ht.1
  have h₁ := tick_mono (of_decide_eq_true (each_sound ht.2 m hm))
  have hw := (Rail.enclosure hv hf 0).neg
  have h₂ : phase R (level (D.get (D.size+D.pick r)).neg) ≤ phase R (-r) := by
    exact phase_le (by norm_num [R]) hw
  unfold Rail.weight Rail.leaf tick
  unfold level at h₂
  unfold tick at h₁
  rw [Int.cast_add,add_mul] at h₁
  linarith only [h₁,hp,h₂]

theorem direction_bound (hv : D.verify = true) (hs : S.verify D n = true) (ht : 0 < D.count)
    (ho : Normalized o) (oo : ¬Inner o) (hw : Fits w (back o))
    (ha : Incoming o a r) (hr : |r| ≤ 1157/1000) (hm : m < n+2)
    (hi : 0 < i) (hd : Descend d i (D.size+D.pick r))
    {k : ℤ} (h : S.screen D n w target i k = true) :
    -tick (Packed.read target m) ≤ D.weight (lane m) r + o.θ-a := by
  have hf := Rail.picked hv hr
  have hl : D.pick r < D.size := hf.1
  have he := (Rail.transfer hv hi hd (by omega) ht
    (Rail.enclosure hv hf 0)).2
  rw [screen,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hu : a-o.θ ≤ degrees k := by
    have hp := abs_le.mp (amplitude ho oo ha hr)
    rcases h.2 with hc|hc
    · exact hp.2.trans (by rw [← half];exact degrees_mono hc)
    by_contra! hz
    have hh : roofHeight (back o) a = -floorHeight o a := by
      rw [roof_eq,floorHeight,support]
      simp only [back]
      ring
    exact exclude_sound (a:=a) (h:= -r) hc hw hz.le
      (by rw [half];exact hp.2) hp.1 hp.2
      (by rw [neg_neg];exact he.lo) (by rw [hh];linarith only [ha.support])
  have h₁ := tick_mono ((Packed.check_sound h.1 m hm).trans (add_le_add
    (descend hs hi hd (by omega) hm).2 le_rfl))
  have h₂ := value hv hs hr hm
  unfold tick at h₁ h₂ ⊢
  push_cast at h₁
  unfold degrees unit at hu
  unfold turnUnit at *
  linarith only [h₁,h₂,hu]

theorem traced (hv : D.verify = true) (hs : S.verify D n = true) (ht : 0 < D.count)
    (ho : Normalized o) (oo : ¬Inner o) (hw : Fits w (back o))
    (ha : Incoming o a r) (hr : |r| ≤ 1157/1000) (hm : m < n+2)
    (hi : 0 < i) (hd : Descend d i (D.size+D.pick r))
    {page : ℕ → ℕ} (h : S.trace D n w target page d i p = true) :
    -tick (Packed.read target m) ≤ D.weight (lane m) r + o.θ-a := by
  induction d generalizing i p with
  | zero => rw [trace] at h;exact direction_bound hv hs ht ho oo hw ha hr hm hi hd h
  | succ d ih =>
    rw [trace] at h
    dsimp only at h
    split at h
    · exact direction_bound hv hs ht ho oo hw ha hr hm hi hd h
    · rw [Bool.and_eq_true] at h
      rw [Descend] at hd
      rcases hd with he|he
      · exact ih (by omega) he h.1
      · exact ih (by omega) he h.2

theorem exposed (hv : D.verify = true) (hs : S.verify D n = true) (ht : 0 < D.count)
    (ho : Normalized o) (oo : ¬Inner o) (hw : Fits w (back o)) (hm : m < n+2)
    {page : ℕ → ℕ} (h : S.trace D n w target page D.depth 1 p = true) :
    FaceBound o (D.weight (lane m)) (-tick (Packed.read target m)) := by
  intro a r ha hr
  have hl : D.pick r < D.size := (Rail.picked hv hr).1
  exact traced hv hs ht ho oo hw ha hr hm (by decide)
    (Ledger.descend _ 1 _ (by rw [one_mul];exact Nat.le_add_right _ _)
      (by change D.size+D.pick r < 2*D.size;omega)) h

end
end Shadow
end ElevenPilot.Badge.Pulse
