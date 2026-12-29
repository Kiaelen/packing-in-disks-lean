module
public import ShortTable
public import ChordSweep
public import ShortDrift

@[expose] public section

/-! ## Endpoint and accumulated angular estimates for a two-square sector -/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three ElevenOuter
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem last {C T : Square} (hc : Normalized C) (oc : ¬Inner C) (it : Inner T)
    (sep : ∀ z, C.inside z → ¬T.inside z) (ord : direction C ≤ direction T)
    (a : 45/100≤T.a) (b : T.a≤64/100) (u : 34/100≤T.b) (v : T.b≤658/1000) :
    direction C ≤ T.θ+degrees 672 := by
  have check : Chord.test ⟨45000,34000,64000,65800⟩ 672 1920 0 false
      0x19c4c007379000d65000729500142b80057fd = true := by decide +kernel
  have fit : Fits ⟨45000,34000,64000,65800⟩ T := by
    norm_num [Fits]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have k : T.b/T.a < √3 := by
    have h : 3/2<√3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg 3]
    exact lt_trans ((div_lt_iff₀ (by linarith : 0<T.a)).mpr (by linarith)) h
  have tau : beta T.a T.b < π/3 := by
    rw [beta,←arctan_sqrt_three]
    exact arctan_strictMono k
  have d : degrees 1920 = π/3 := by unfold degrees unit;push_cast;ring
  by_contra! bad
  refine Chord.test_sound hc it oc (fun z ht h => sep z h ht)
    fit (by linarith only [bad]) ?_ (by simp) check
  unfold direction at ord ⊢
  linarith only [ord,d,tau]

def Located (t : Vertex) (R : Site) (q : Square) :=
  ∃ near, Level t.X t.Y near q.a q.b (R.arrive.rate q) (-R.leave.rate q)

theorem Located.gap {t R q} (h : Located t R q) : 0≤R.arrive.rate q+R.leave.rate q := by
  obtain ⟨_,g⟩ := h
  linarith only [g.nonneg]

theorem both {B C : Square} {P Q : Site} {b c : Vertex} {a U V : ℝ}
    (hb : Located b P B) (hc : Located c Q C)
    (hbx : |b.X|≤1541/1000) (hby : |b.Y|≤1541/1000)
    (hcx : |c.X|≤1541/1000) (hcy : |c.Y|≤1541/1000)
    (ab : U+P.arrive.rate B-1/8000 ≤ B.θ-a-π/2)
    (bc : P.leave.rate B+Q.arrive.rate C-1/8000 ≤ C.θ-B.θ)
    (ct : C.θ-a-π/2 ≤ V-Q.leave.rate C+1/8000)
    (hu : -3/1000≤U) (hv : V≤3/1000) (hd : V-U≤11/8000) :
    Close b B a ∧ Close c C a := by
  have p := hb.gap
  have q := hc.gap
  obtain ⟨_,x⟩ := hb
  obtain ⟨_,y⟩ := hc
  exact ⟨x.close hbx hby (by linarith only [hd,ab,bc,ct,q])
      (by linarith only [hu,ab]) (by linarith only [hv,bc,ct,q]),
    y.close hcx hcy (by linarith only [hd,ab,bc,ct,p])
      (by linarith only [hu,ab,bc,p]) (by linarith only [hv,ct])⟩

end
end ElevenPilot.Short
