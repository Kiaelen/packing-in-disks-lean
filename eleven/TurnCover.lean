module
public import TurnMesh
@[expose] public section

/-!
# Cover of all admissible inner locations

The tree partitions the half with nonnegative transverse coordinate.
Each leaf carries two consecutive labels, for that rectangle and its
reflection. The rectangle is trimmed using the folded and roof bounds.
-/
namespace ElevenPilot.Mesh
open Real Twelve Twelve.Three StarterPanel GapPrice
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def initial : Cell := ⟨34299,0,65701,55000⟩

def cut (w : Cell) : Cell :=
  ⟨max w.a w.b,w.b,min w.c (110000-w.b),
   min (min w.c (110000-w.b)) (min w.d (110000-max w.a w.b))⟩

def same (w v : Cell) : Bool :=
  decide (w.a = v.a ∧ w.b = v.b ∧ w.c = v.c ∧ w.d = v.d)

def mate (i : ℕ) : ℕ := if i % 2 = 0 then i+1 else i-1

inductive Tree where
  | tile (i : ℕ)
  | splitX (k : ℤ) (l r : Tree)
  | splitY (k : ℤ) (l r : Tree)

def verify (S : Sheet) : Tree → Cell → Bool
  | .tile i,w => decide (i+1 < S.count ∧ i % 2 = 0) &&
      same (S.label i).w (cut w) && same (S.label (i+1)).w (reflect (cut w))
  | .splitX k l r,w =>
    let v := cut w
    verify S l {v with c := k} && verify S r {v with a := k}
  | .splitY k l r,w =>
    let v := cut w
    verify S l {v with d := k} && verify S r {v with b := k}

noncomputable section
variable {q : Square} {w v : Cell} {S : Sheet} {i : ℕ}

theorem same_eq (h : same w v = true) : w = v := by
  simp only [same,decide_eq_true_eq] at h
  cases w; cases v; simp_all

theorem mate_twice (i : ℕ) : mate (mate i) = i := by
  unfold mate
  split_ifs <;> omega

structure Located (S : Sheet) (i : ℕ) (q : Square) : Prop where
  direct : Uses S i q
  reflected : Uses S (mate i) (mirror q)

theorem Located.flip (h : Located S i q) : Located S (mate i) (mirror q) :=
  ⟨h.reflected,by rw [mate_twice,mirror_mirror]; exact h.direct⟩

theorem Located.lift (h : Located S i q) (k : ℤ) : Located S i (jump q k) :=
  ⟨⟨h.direct.bound,h.direct.cell⟩,⟨h.reflected.bound,h.reflected.cell⟩⟩

theorem cut_fit (hq : InnerBounds q) (hw : Fits w q) : Fits (cut w) q := by
  have ha := hq.roof
  have hb := (le_abs_self q.b).trans hq.folded
  have hc := le_abs_self q.b
  have hi : (↑(max w.a w.b:ℤ):ℝ) ≤ 100000*q.a := by
    push_cast
    exact max_le hw.1 (by linarith only [hw.2.1,hb])
  have hj : 100000*q.a ≤ (↑(min w.c (110000-w.b):ℤ):ℝ) := by
    push_cast
    exact le_min hw.2.2.1 (by linarith only [hw.2.1,hc,ha])
  exact ⟨hi,hw.2.1,hj,by
    dsimp [cut]
    push_cast
    apply le_min
    · push_cast at hj
      linarith only [hb,hj]
    · exact le_min hw.2.2.2 (by push_cast at hi; linarith only [hi,hc,ha])⟩

theorem covers_positive {z : Tree} (v : verify S z w = true)
    (hq : InnerBounds q) (hw : Fits w q) : ∃ i, i % 2 = 0 ∧ Located S i q := by
  induction z generalizing w with
  | tile i =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨hl,he⟩,hu⟩,hr⟩ := v
    have hc := cut_fit hq hw
    refine ⟨i,he,⟨⟨by omega,by rw [same_eq hu]; exact hc⟩,?_⟩⟩
    rw [mate,ite_eq_left he]
    exact ⟨hl,by rw [same_eq hr]; exact fits_mirror hc⟩
  | splitX k _ _ l r =>
    have hc := cut_fit hq hw
    rw [verify,Bool.and_eq_true] at v
    rcases le_total (100000*q.a) (k:ℝ) with h|h
    · exact l v.1 ⟨hc.1,hc.2.1,h,hc.2.2.2⟩
    · exact r v.2 ⟨h,hc.2⟩
  | splitY k _ _ l r =>
    have hc := cut_fit hq hw
    rw [verify,Bool.and_eq_true] at v
    rcases le_total (100000*q.b) (k:ℝ) with h|h
    · exact l v.1 ⟨hc.1,hc.2.1,hc.2.2.1,h⟩
    · exact r v.2 ⟨hc.1,h,hc.2.2⟩

theorem init_fit (hq : InnerBounds q) (hb : 0 ≤ q.b) : Fits initial q := by
  have hy := (le_abs_self q.b).trans_lt hq.height
  unfold Fits initial
  norm_num
  repeat' first | constructor | linarith only [hq.low,hb,hq.high,hy]

theorem covers {z : Tree} (v : verify S z initial = true) (hq : InnerBounds q) :
    ∃ i, Located S i q := by
  rcases le_total 0 q.b with hb|hb
  · obtain ⟨i,_,h⟩ := covers_positive v hq (init_fit hq hb)
    exact ⟨i,h⟩
  · have hr : InnerBounds (mirror q) := by
      refine ⟨hq.low,hq.high,?_,?_,?_,?_⟩
      · simpa [mirror,abs_neg] using hq.folded
      · simpa [mirror,abs_neg] using hq.height
      · simpa [mirror,d2,neg_sq] using hq.norm
      · simpa [mirror,abs_neg] using hq.roof
    obtain ⟨i,_,h⟩ := covers_positive v hr (init_fit hr (neg_nonneg.mpr hb))
    exact ⟨mate i,by simpa only [mirror_mirror] using h.flip⟩

end
end ElevenPilot.Mesh
