module
public import ShortEntry
public import ShortNarrow

@[expose] public section

/-! ## Profiles with two independent endpoint prices

The middle squares carry opposite prices on their two incident edges.
The same middle square and the same chart index are used on both sides.
Thus both prices cancel when the three inequalities are added.
-/
namespace ElevenPilot.Short.Profile
open Real Twelve
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {P Q R S : ℕ → Site} {f g : Square → ℝ}
  {i j k m n : ℕ} {a b c u v : ℤ} {A B C T : Square}

def Middle (P : ℕ → Site) (i j : ℕ) (a b : ℤ) :=
  ∀ {q : Square}, Normalized q → ¬Inner q → inWall q →
    (a:ℝ)≤localY q → localY q≤b →
    ∃ t, i≤t ∧ t<j ∧ (P t).Holds q ∧ (P t).leave = (P t).arrive.inv

theorem mid_tile {W : Slice} (l : (P i).body=W.left.box) (r : (P (i+1)).body=W.right.box)
    (left : (P i).leave = (P i).arrive.inv) (right : (P (i+1)).leave = (P (i+1)).arrive.inv)
    (h : (W.check && (P i).check && (P (i+1)).check)=true) :
    Middle P i (i+2) W.span.y W.span.z := by
  intro q hn ho hw hl hr
  simp only [Bool.and_eq_true] at h
  rcases Slice.cover hn ho hw hl hr h.1.1 with p|p
  · refine ⟨i,le_rfl,by omega,holds hn ?_ h.1.2,left⟩
    rw [l]
    exact Strip.encloses p
  · refine ⟨i+1,by omega,by omega,holds hn ?_ h.2,right⟩
    rw [r]
    exact Strip.encloses p

theorem mid_join (x : Middle P i j a b) (y : Middle P j k b c) (w : i≤j ∧ j≤k) :
    Middle P i k a c := by
  intro q hn ho hw hl hr
  rcases le_total (localY q) (b:ℝ) with e|e
  · obtain ⟨r,p,t,z⟩ := x hn ho hw hl e
    exact ⟨r,p,by omega,z⟩
  · obtain ⟨r,p,t,z⟩ := y hn ho hw e hr
    exact ⟨r,by omega,t,z⟩

def Start (P : ℕ → Site) (f : Square → ℝ) (i j : ℕ) (a b : ℤ) :=
  ∀ {q : Square}, Normalized q → inWall q → 13/10≤q.a →
    (a:ℝ)≤localY q → localY q≤b →
    ∃ t, i≤t ∧ t<j ∧ (P t).Holds q ∧ f q≤(P t).leave.rate q

theorem start_tile {d e : ℤ} (shape : (P i).body=(Strip.mk a b 1300000 1300000 d e).box)
    (ok : (upperCheck (Strip.mk a b 1300000 1300000 d e) u v && (P i).check)=true)
    (price : ∀ q : Square, f q≤(P i).leave.rate q) :
    Start P f i (i+1) a b := by
  intro q hn hw hx hl hr
  rw [Bool.and_eq_true] at ok
  have h := ok.1
  rw [upperCheck,decide_eq_true_eq] at h
  obtain ⟨x,y,px,py,s,w⟩ := weights h.2.2.2.2.2.2 hl hr
  refine ⟨i,le_rfl,by omega,holds hn ?_ ok.2,price q⟩
  rw [shape]
  refine Strip.encloses ⟨x,y,px,py,s,w,?_,upper_bound px py s w hw ok.1⟩
  norm_num [localX]
  linarith only [s,hx]

theorem start_join (x : Start P f i j a b) (y : Start P f j k b c) (w : i≤j ∧ j≤k) :
    Start P f i k a c := by
  intro q hn hw hx hl hr
  rcases le_total (localY q) (b:ℝ) with e|e
  · obtain ⟨r,p,t,z⟩ := x hn hw hx hl e
    exact ⟨r,p,by omega,z⟩
  · obtain ⟨r,p,t,z⟩ := y hn hw hx e hr
    exact ⟨r,by omega,t,z⟩

def Finish (P : ℕ → Site) (g : Square → ℝ) (i j : ℕ) (a b : ℤ) :=
  ∀ {q t : Square}, Before q t → EndRange t → (a:ℝ)≤localX t → localX t≤b →
    ∃ r, i≤r ∧ r<j ∧ Enclosed (P r).body t ∧ direction q≤t.θ+degrees (P r).last ∧
      g t≤(P r).arrive.rate t

def good (a b n : ℤ) : Bool :=
  decide ((b≤400000 ∧ n=1120) ∨
    (400000≤a ∧ b≤450000 ∧ n=800) ∨ (450000≤a ∧ n=672))

theorem end_tile (shape : (P i).body=(Strip.mk 320000 658000 a a b b).box)
    (ok : good a b (P i).last=true)
    (price : ∀ q : Square, g q≤(P i).arrive.rate q) : Finish P g i (i+1) a b := by
  intro q t ht hn hl hr
  refine ⟨i,le_rfl,by omega,?_,?_,price _⟩
  · rw [shape]
    exact box_fits (by decide) (by norm_num [localY];linarith only [hn.c])
      (by norm_num [localY];linarith only [hn.d]) hl hr
  unfold localX at hl hr
  rw [good,decide_eq_true_eq] at ok
  rcases ok with ⟨u,p⟩|⟨u,v,p⟩|⟨u,p⟩
  · rw [p]
    exact ht.cap35 hn (by have k := Int.cast_le (R:=ℝ) |>.mpr u;push_cast at k;linarith only [k,hr])
  · rw [p]
    have l := Int.cast_le (R:=ℝ) |>.mpr u
    have r := Int.cast_le (R:=ℝ) |>.mpr v
    push_cast at l r
    exact ht.cap25 hn (by linarith only [l,hl]) (by linarith only [r,hr])
  · rw [p]
    exact ht.cap21 hn (by have k := Int.cast_le (R:=ℝ) |>.mpr u;push_cast at k;linarith only [k,hl])

theorem end_join (x : Finish P f i j a b) (y : Finish P f j k b c) (w : i≤j ∧ j≤k) :
    Finish P f i k a c := by
  intro q t ht hn hl hr
  rcases le_total (localX t) (b:ℝ) with e|e
  · obtain ⟨r,p,d,z⟩ := x ht hn hl e
    exact ⟨r,p,by omega,z⟩
  · obtain ⟨r,p,d,z⟩ := y ht hn e hr
    exact ⟨r,by omega,d,z⟩

theorem chain {bias : ℤ} {l : ℕ} (s : Narrow.Sector A B C T)
    (ax : 13/10≤A.a) (ay : (a:ℝ)≤localY A) (az : localY A≤b)
    (tx : (u:ℝ)≤localX T) (tz : localX T≤v) (endpoints : EndRange T)
    (p : Start P f 0 i a b) (q : Middle Q 0 j (-1066000) 1066000)
    (r : Middle R 0 k (-1066000) 1066000) (t : Finish S g 0 l u v)
    (ab : Edge.Valid ⟨P,Q,j,1198,157079633-bias⟩ 0 (i*j))
    (bc : Edge.Valid ⟨Q,R,k,1198,-bias⟩ 0 (j*k))
    (ct : Edge.Valid ⟨R,S,l,0,-bias⟩ 0 (k*l)) :
    f A + g T - 3*(bias:ℝ)/10^8 ≤ T.θ-A.θ-π/2 := by
  obtain ⟨d,_,hd,pa,ha⟩ := p s.na s.wa ax ay az
  obtain ⟨b₁,b₂⟩ := range_outer s.nb s.wb
  obtain ⟨e,_,he,pb,hb⟩ := q s.nb s.ob s.wb (by push_cast;exact b₁) (by push_cast;exact b₂)
  obtain ⟨c₁,c₂⟩ := range_outer s.nc s.wc
  obtain ⟨h,_,hh,pc,hc⟩ := r s.nc s.oc s.wc (by push_cast;exact c₁) (by push_cast;exact c₂)
  have prior : Before C T := ⟨s.nc,s.oc,s.it,s.sct,s.dct⟩
  obtain ⟨z,_,hz,pt,hr,ht⟩ := t prior endpoints tx tz
  have wt : wide T := by
    rw [wide,abs_le,abs_le,localX,localY]
    exact ⟨⟨by linarith only [endpoints.a],by linarith only [endpoints.b]⟩,
      ⟨by linarith only [endpoints.c],by linarith only [endpoints.d]⟩⟩
  have g₁ := outer_tick pa pb s.na s.nb s.oa s.ob s.sab s.dab
  have g₂ := outer_tick pb pc s.nb s.nc s.ob s.oc s.sbc s.dbc
  have g₃ : degrees ((R h).first-(S z).last+0) ≤ T.θ-C.θ := by
    rw [add_zero,degrees_sub]
    unfold direction at hr
    linarith only [hr,pc.2.1]
  have x₁ := Edge.Valid.run (n:=i) (i:=d) (j:=e) ab hd he pa.1 pb.1
    (broad s.na) (broad s.nb) s.sab g₁
  have x₂ := Edge.Valid.run (n:=j) (i:=e) (j:=h) bc he hh pb.1 pc.1
    (broad s.nb) (broad s.nc) s.sbc g₂
  have x₃ := Edge.Valid.run (n:=k) (i:=h) (j:=z) ct hh hz pc.1 pt
    (broad s.nc) wt s.sct g₃
  simp only [hb,hc,Price.rate_inv] at x₁ x₂ x₃
  push_cast at x₁ x₂ x₃
  linarith only [ha,ht,x₁,x₂,x₃,pi_lt_d20]

end
end ElevenPilot.Short.Profile
