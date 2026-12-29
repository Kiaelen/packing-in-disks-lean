module
public import ElevenSupport
public import ElevenPairs
public import ElevenSparse

@[expose] public section

/-!
# Direct path costs

The two support records at an inner vertex concern its local frame
and the reflected frame. A full turn is added to the destination
exactly when the path crosses the chosen origin in the cyclic order.
-/

namespace ElevenPilot.Path
open Twelve Twelve.Three ElevenOuter Real LaneTest
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def angle (q : Square) := q.θ / unit
def lift (q : Square) (w : Bool) := if w then jump q 1 else q
def turnOffset (w : Bool) : ℤ := if w then 11520 else 0

theorem angle_lift (q : Square) (w : Bool) :
    angle (lift q w) = angle q + turnOffset w := by
  cases w
  · simp [lift,turnOffset]
  · have h := full
    unfold degrees at h
    simp only [angle,lift,jump,turnOffset,ite_true,Int.cast_one,one_mul]
    rw [add_div,← h,mul_div_cancel_right₀ _ unit_pos.ne']

theorem angle_of_bound {k : ℤ} {q t : Square} (h : degrees k ≤ t.θ-q.θ) :
    (k:ℝ) ≤ angle t - angle q := by
  rw [angle,angle,←sub_div,le_div_iff₀ unit_pos]
  exact h

def fcode (s : ℕ) := s &&& 1569275433846670190958947355801916604025588861116008628223
def bcode (s : ℕ) := fcode (s >>> 190)
def prior (s : ℕ) := (s >>> 380) &&& 2047
def fref (s : ℕ) := (s >>> 391) &&& 65535
def bref (s : ℕ) := s >>> 407
def box (s : ℕ) := unpack (fcode s)

structure Ready (q : Square) (s : ℕ) : Prop where
  norm : Normalized q
  inner : Inner q
  fits : Fits (box s) q
  plus : Forward q (degrees (centre (fcode s))) (degrees (reach (fcode s)))
  minus : Backward q (degrees (centre (bcode s))) (degrees (reach (bcode s)))

def checkRecord (K : Codes) (n s : ℕ) : Bool :=
  decide (fref s < n ∧ bref s < n ∧ K (fref s) = fcode s ∧ K (bref s) = bcode s) &&
  narrowCell true (reflect (box s)) (unpack (bcode s))

theorem record_sound {K : Codes} {n s : ℕ} {q : Square} (keys : ArgSpan K 0 n)
    (hn : Normalized q) (hi : Inner q) (f : Fits (box s) q)
    (h : checkRecord K n s=true) : Ready q s := by
  simp only [checkRecord,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,c,d⟩,e⟩ := h
  have hf : ValidArg (fcode s) := by rw [←c]; exact keys _ (Nat.zero_le _) a
  have hb : ValidArg (bcode s) := by rw [←d]; exact keys _ (Nat.zero_le _) b
  have nm := norm_mirror hn
  have im := (inner_mirror q).mpr hi
  have fm := narrow_sound (k:=true) nm im (fits_mirror f) e
  refine ⟨hn,hi,f,(hf hn hi f).2,?_⟩
  intro o no oo sep ord
  have g := (hb nm im fm).2 (norm_mirror no) (mt (inner_mirror o).mp oo) (sep_mirror sep)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg ord)
  rw [direction_mirror,endpoint_mirror] at g
  simp only [mirror] at g
  exact ⟨by linarith only [g.1],by linarith only [g.2]⟩

def price (i j m : ℕ) : ℤ :=
  let c := centre (fcode i)+centre (bcode j)+((m:ℤ)-1)*1197
  let e := reach (fcode i)+reach (bcode j)+(((m-2)%2:ℕ):ℤ)*1272+
    (((m-2)/2:ℕ):ℤ)*2656
  if m<2 then c else max c e

theorem price_sound {i j m : ℕ} {w : Bool} {q t : Square}
    (a : Ready q i) (b : Ready t j) (gap : Gap q (lift t w) m)
    (hm : 1≤m) (hn : m≤6) : degrees (price i j m) ≤ (lift t w).θ-q.θ := by
  have hb : Backward (lift t w) (degrees (centre (bcode j))) (degrees (reach (bcode j))) := by
    cases w
    · exact b.minus
    · exact Backward.jump b.minus
  have hh := gap.path_cost hm hn a.plus hb
  have hc : degrees (centre (fcode i)+centre (bcode j)+((m:ℤ)-1)*1197) ≤
      (lift t w).θ-q.θ := by
    have z := hh.1
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h2 := mul_nonneg (sub_nonneg.mpr h1) pi_pos.le
    unfold degrees unit at z ⊢
    push_cast
    linarith only [z,h2]
  simp only [price]
  split
  · exact hc
  · next h =>
    rcases max_choice (centre (fcode i)+centre (bcode j)+((m:ℤ)-1)*1197)
      (reach (fcode i)+reach (bcode j)+(((m-2)%2:ℕ):ℤ)*1272+(((m-2)/2:ℕ):ℤ)*2656) with e|e
    · rw [e];exact hc
    · rw [e]
      have z := hh.2 (le_of_not_gt h)
      have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((m-2)%2)) pi_pos.le
      unfold degrees unit at z ⊢
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
      linarith only [z,hp]

def direct (i j m : ℕ) (w : Bool) (k : ℕ) : Bool :=
  frameBound (box i) (box j) (price i j m) ((k:ℤ)-32768+turnOffset w)

theorem direct_sound {i j m k : ℕ} {w : Bool} {q t : Square}
    (a : Ready q i) (b : Ready t j) (gap : Gap q (lift t w) m)
    (hm : 1≤m) (hn : m≤6) (h : direct i j m w k=true) :
    (k:ℝ) ≤ 32768+(angle t-angle q) := by
  have fb : Fits (box j) (lift t w) := by
    cases w <;> exact b.fits
  have z := angle_of_bound (frameBound_sound h a.fits fb gap.separated
    (price_sound a b gap hm hn))
  rw [angle_lift] at z
  push_cast at z
  linarith only [z]

def central (s : ℕ) := decide ((box s).c < 50000)

theorem central_inside {s : ℕ} {q : Square} (h : Ready q s) (e : central s=true) :
    q.inside (0,0) := by
  have he := Int.cast_lt (R:=ℝ) |>.mpr (of_decide_eq_true e)
  push_cast at he
  have hx : q.a < 1/2 := by linarith only [he,h.fits.2.2.1]
  simpa only [Square.inside,frame,zero_mul,mul_zero,add_zero,sub_zero,zero_sub,abs_neg,
    abs_of_pos h.norm.large] using And.intro hx (h.norm.folded.trans_lt hx)

theorem central_false {i j m : ℕ} {w : Bool} {q t : Square}
    (a : Ready q i) (b : Ready t j) (g : Gap q (lift t w) m)
    (h : (central i && central j)=true) : False := by
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp h
  apply g.separated _ (central_inside a h1)
  cases w
  · exact central_inside b h2
  · exact (jump_inside _ _ _).mpr (central_inside b h2)

end
end ElevenPilot.Path
