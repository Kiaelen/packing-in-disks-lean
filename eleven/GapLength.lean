module
public import ElevenPairSpan
public import ElevenOuterGap
public import ElevenOrderData

@[expose] public section
/-! ## Transfer of two one-sided estimates along consecutive outer witnesses -/
namespace ElevenPilot
open Twelve Real ElevenOuter
noncomputable section
set_option maxHeartbeats 2000000

def Forward (q : Square) (c e : ℝ) : Prop :=
  ∀ {o : Square}, Normalized o → ¬Inner o → (∀ z, q.inside z → ¬o.inside z) →
  direction q ≤ direction o → q.θ+c ≤ direction o ∧ q.θ+e ≤ endpoint o

def Backward (q : Square) (c e : ℝ) : Prop :=
  ∀ {o : Square}, Normalized o → ¬Inner o → (∀ z, q.inside z → ¬o.inside z) →
  direction o ≤ direction q → direction o+c ≤ q.θ ∧ startpoint o+e ≤ q.θ

theorem Backward.jump {q : Square} {c e : ℝ} (h : Backward q c e) :
    Backward (ElevenPilot.jump q 1) c e := by
  intro o no io ho lo
  rw [jump_direction] at lo
  have hl : direction (ElevenPilot.jump o (-1)) ≤ direction q := by
    rw [jump_direction]
    push_cast at *
    linarith
  have hx := h (no.jump (-1)) (fun hi => io ((jump_inner _ _).mp hi))
    (fun z hq h' => ho z ((jump_inside _ _ _).mpr hq) ((jump_inside _ _ _).mp h')) hl
  rw [jump_direction,jump_startpoint] at hx
  simp only [ElevenPilot.jump]
  push_cast at *
  constructor <;> linarith only [hx]

theorem Gap.path_cost {q t : Square} {n : ℕ} (g : Gap q t n) (hn : 1 ≤ n) (_hn' : n ≤ 6)
    {c e d f : ℝ} (a : Forward q c e) (b : Backward t d f) :
    q.θ+c+d+((n:ℝ)-1)*(38328*π/(1024*180)) ≤ t.θ ∧
    (2≤n → q.θ+e+f+(((n-2)%2:ℕ):ℝ)*(40730*π/(1024*180))+
      (((n-2)/2:ℕ):ℝ)*(83*π/180) ≤ t.θ) := by
  obtain ⟨O,nor,out,sepQ,sepT,sep,left,right,order⟩ := g.outer
  have first := a (nor ⟨0,by omega⟩) (out _) (sepQ _) (left _)
  have last := b (nor ⟨n-1,by omega⟩) (out _) (sepT _) (right _)
  have arc (i j : Fin n) (h : i<j) :=
    arc_before (nor i) (nor j) (out i) (out j) (sep i j h.ne) (order h.le)
  have dir (i j : Fin n) (h : i<j) :=
    outer_gap (nor i) (nor j) (out i) (out j) (sep i j h.ne) (order h.le)
  have pair (i j : Fin n) (h : i<j) :=
    outer_pair_span (nor i) (nor j) (out i) (out j) (sep i j h.ne) (order h.le)
  constructor
  · have H (j : ℕ) (hj : j<n) :
        q.θ+c+(j:ℝ)*(38328*π/(1024*180)) ≤ direction (O ⟨j,hj⟩) := by
      induction j with
      | zero => simpa using first.1
      | succ j ih =>
        have h0 : j<n := by omega
        have step := dir ⟨j,h0⟩ ⟨j+1,hj⟩ (by simp)
        rw [Nat.cast_succ]
        linarith only [step,ih h0]
    have hh := H (n-1) (by omega)
    rw [Nat.cast_sub hn,Nat.cast_one] at hh
    linarith only [hh,last.1]
  intro hw
  have H (j : ℕ) (hj : j+1<n) :
      q.θ+e+((j%2:ℕ):ℝ)*(40730*π/(1024*180))+((j/2:ℕ):ℝ)*(83*π/180) ≤
      startpoint (O ⟨j+1,hj⟩) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 =>
        have step := arc ⟨0,by omega⟩ ⟨1,hj⟩ (by simp)
        norm_num
        linarith only [step,first.2]
      | 1 =>
        have h1 : 1<n := by omega
        have s0 := arc ⟨0,by omega⟩ ⟨1,h1⟩ (by simp)
        have s1 := arc ⟨1,h1⟩ ⟨2,hj⟩ (by simp)
        have h2 := (ordered_arcs (nor ⟨1,h1⟩) (out _)).2.2.1
        unfold strongWidth at h2
        norm_num
        linarith only [first.2,s0,s1,h2]
      | j+2 =>
        have h1 : j+1<n := by omega
        have h2 : j+2<n := by omega
        have s1 := pair ⟨j+1,h1⟩ ⟨j+2,h2⟩ (by simp)
        have s2 := arc ⟨j+2,h2⟩ ⟨j+2+1,hj⟩ (by simp)
        rw [show (j+2)%2=j%2 by omega,show (j+2)/2=j/2+1 by omega,Nat.cast_add,Nat.cast_one]
        linarith only [s1,s2,ih j (by omega) h1]
  have gg := H (n-2) (by omega)
  rw [show (⟨n-2+1,by omega⟩:Fin n) = ⟨n-1,by omega⟩ by ext; dsimp; omega] at gg
  linarith only [gg,last.2]

end
end ElevenPilot
