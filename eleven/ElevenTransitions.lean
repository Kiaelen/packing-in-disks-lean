module
public import ElevenCosts

@[expose] public section

/-! ## Transition rules for a finite family of inner labels -/
namespace ElevenPilot.Path
open Twelve Twelve.Three Real LaneTest
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

structure Domain where
  size : ℕ
  key : Codes

structure Selected (q : Square) (P : Domain) (x : ℕ) : Prop where
  index : x < P.size
  ready : Ready q (P.key x)

def Known (P : Domain) : Prop :=
  ∀ i, i < P.size → ∀ {q : Square}, Normalized q → Inner q →
    Fits (box (P.key i)) q → Ready q (P.key i)

theorem known_of {K : Codes} {n : ℕ} {P : Domain} (keys : ArgSpan K 0 n)
    (h : sweep (fun i => checkRecord K n (P.key i)) 0 P.size=true) : Known P := by
  intro i hi q hn hq hf
  have hc := sweep_sound (f:=fun j => checkRecord K n (P.key j)) (i:=i)
    h (Nat.zero_le _) (by omega)
  exact record_sound keys hn hq hf hc

def goto (P : Domain) (i : ℕ) (r : Cell) (code : ℕ) : Bool :=
  let j := code &&& 2047
  if j < P.size then
    decide (prior (P.key j)=i) && narrowCell true r (box (P.key j))
  else
    impossibleCell true r ||
    (narrowCell true r (unpack (code >>> 11)) && impossibleCell true (unpack (code >>> 11)))

theorem goto_sound {P : Domain} {q : Square} {i code : ℕ} {r : Cell}
    (kn : Known P) (hn : Normalized q) (hi : Inner q)
    (hr : Fits r q) (h : goto P i r code=true) :
    ∃ j, Selected q P j ∧ prior (P.key j)=i := by
  simp only [goto] at h
  split at h
  · next hj =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,⟨hj,kn _ hj hn hi (narrow_sound (k:=true) hn hi hr h.2)⟩,h.1⟩
  · simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact (possible (k:=true) hn hi hr h).elim
    · exact (possible (k:=true) hn hi (narrow_sound (k:=true) hn hi hr h.1) h.2).elim

def stepKey (P D : Domain) (A B C : Matrix) (a b c i code : ℕ) : Bool :=
  let w := box (P.key i)
  let x := coord (code >>> 3)
  let l := code >>> 22
  let r := code >>> 109
  match code &&& 7 with
  | 0 => goto D i (left w x) l && goto D i (right w x) r
  | 1 => goto D i (bottom w x) l && goto D i (top w x) r
  | 2 => emptyRow (A i) a
  | 3 => emptyRow (B i) b
  | _ => emptyRow (C i) c

def advance (P D : Domain) (A B C : Matrix) (a b c : ℕ) (patch : Codes) : Bool :=
  sweep (fun i => stepKey P D A B C a b c i (patch i)) 0 P.size

theorem advance_sound {P D : Domain} {A B C : Matrix} {a b c : ℕ} {patch : Codes}
    {q : Square} {i x y z : ℕ} {d e f : ℝ}
    (known : Known D) (h : advance P D A B C a b c patch=true)
    (u : Selected q P i) (hx : x<a) (hy : y<b) (hz : z<c)
    (v : Holds (A i) x d) (w : Holds (B i) y e) (s : Holds (C i) z f) :
    ∃ j, Selected q D j ∧ prior (D.key j)=i := by
  have hc := sweep_sound (f:=fun i => stepKey P D A B C a b c i (patch i))
    (i:=i) h (Nat.zero_le _) (by simpa using u.index)
  simp only [stepKey] at hc
  have go {r code} := @goto_sound D q i code r known u.ready.norm u.ready.inner
  split at hc
  · rw [Bool.and_eq_true] at hc
    exact (cutX u.ready.fits _).elim (fun hr => go hr hc.1) (fun hr => go hr hc.2)
  · rw [Bool.and_eq_true] at hc
    exact (cutY u.ready.fits _).elim (fun hr => go hr hc.1) (fun hr => go hr hc.2)
  · exact (emptyRow_false hx v hc).elim
  · exact (emptyRow_false hy w hc).elim
  · exact (emptyRow_false hz s hc).elim

def directPair (P D : Domain) (R A B : Matrix) (m i j : ℕ) : Bool :=
  let x := P.key i
  let y := D.key j
  let r := R (prior x)
  let a := atLane r.lo (prior y)
  let b := atLane r.neg (prior y)
  let u := atLane (A i).lo j
  let v := atLane (A i).neg j
  decide (65536 < a+b) || (central x && central y) ||
    (decide (u=atLane (B j).neg i ∧ v=atLane (B j).lo i) &&
     (decide (u≤a) || direct x y m false u) &&
     (decide (v≤b) || direct y x (7-m) true v))

structure Both (q t : Square) (m : ℕ) : Prop where
  small : 1 ≤ m
  large : m ≤ 6
  forward : Gap q t m
  backward : Gap t (jump q 1) (7-m)

theorem directPair_sound {P D : Domain} {R A B : Matrix} {m i j : ℕ} {q t : Square}
    (g : Both q t m) (u : Selected q P i) (v : Selected t D j)
    (r : Holds (R (prior (P.key i))) (prior (D.key j)) (angle t-angle q))
    (h : directPair P D R A B m i j=true) :
    Holds (A i) j (angle t-angle q) ∧ Holds (B j) i (angle q-angle t) := by
  simp only [directPair,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨⟨⟨e,f⟩,l⟩,k⟩
  · have hx := Nat.cast_lt (α:=ℝ) |>.mpr h
    push_cast at hx
    linarith only [r.1,r.2,hx]
  · exact (central_false (w:=false) u.ready v.ready g.forward
      ((Bool.and_eq_true _ _).mpr h)).elim
  · have hl : (atLane (A i).lo j:ℝ) ≤ 32768+(angle t-angle q) := by
      rcases l with l|l
      · exact (Nat.cast_le.mpr l).trans r.1
      · exact direct_sound (w:=false) u.ready v.ready g.forward g.small g.large l
    have hu : (atLane (A i).neg j:ℝ) ≤ 32768-(angle t-angle q) := by
      rcases k with k|k
      · exact (Nat.cast_le.mpr k).trans r.2
      · have he := direct_sound (w:=true) v.ready u.ready g.backward
          (by have := g.large;omega) (by have := g.small;omega) k
        linarith only [he]
    refine ⟨⟨hl,hu⟩,?_⟩
    rw [Holds,←e,←f]
    exact ⟨by linarith only [hu],by linarith only [hl]⟩

def PairSpan (P D : Domain) (R A B : Matrix) (m a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∀ j, j < D.size → directPair P D R A B m i j=true

theorem verifyPairs {P D : Domain} {R A B : Matrix} {m a b : ℕ}
    (h : sweep (fun i => sweep (directPair P D R A B m i) 0 D.size) a (b-a)=true) :
    PairSpan P D R A B m a b := by
  intro i lo hi j hj
  have he := sweep_sound (f:=fun i => sweep (directPair P D R A B m i) 0 D.size)
    h lo (by omega)
  exact sweep_sound he (Nat.zero_le _) (by simpa using hj)

theorem mergePairs {P D : Domain} {R A B : Matrix} {m a b c : ℕ}
    (f : PairSpan P D R A B m a b) (g : PairSpan P D R A B m b c) :
    PairSpan P D R A B m a c := by
  intro i lo hi j hj
  rcases lt_or_ge i b with hb|hb
  · exact f _ lo hb j hj
  · exact g _ hb hi j hj

theorem usePairs {P D : Domain} {R A B : Matrix} {m i j x y : ℕ} {q t : Square}
    (h : PairSpan P D R A B m 0 P.size)
    (g : Both q t m) (u : Selected q P i) (v : Selected t D j)
    (hx : prior (P.key i)=x) (hy : prior (D.key j)=y)
    (r : Holds (R x) y (angle t-angle q)) :
    Holds (A i) j (angle t-angle q) ∧ Holds (B j) i (angle q-angle t) := by
  subst x y
  exact directPair_sound g u v r (h i (Nat.zero_le _) u.index j v.index)

def LiftSpan (A B R S : Matrix) (n a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∀ (j k : ℕ) (x y : ℝ), k<n →
    Holds (A i) k x → Holds (B j) k y → Holds (R i) j (x-y) → Holds (S i) j (x-y)

theorem verifyLift {A B R S : Matrix} {n a b : ℕ} (patch : Codes)
    (h : sweep (fun i => liftRow (A i) B (R i) (S i) n (patch i)) a (b-a)=true) :
    LiftSpan A B R S n a b := by
  intro i lo hi j k x y hk ha hb hr
  have he := sweep_sound (f:=fun i => liftRow (A i) B (R i) (S i) n (patch i))
    h lo (by omega)
  exact liftRow_sound hk ha hb hr he

theorem mergeLift {A B R S : Matrix} {n a b c : ℕ}
    (f : LiftSpan A B R S n a b) (g : LiftSpan A B R S n b c) :
    LiftSpan A B R S n a c := by
  intro i lo hi j k x y hk ha hb hr
  rcases lt_or_ge i b with e|e
  · exact f _ lo e j k x y hk ha hb hr
  · exact g _ e hi j k x y hk ha hb hr

theorem useLift {A B R S : Matrix} {n m i j k : ℕ} {x y z : ℝ}
    (h : LiftSpan A B R S n 0 m) (hi : i < m) (hk : k<n)
    (a : Holds (A i) k (z-x)) (b : Holds (B j) k (z-y))
    (r : Holds (R i) j (y-x)) : Holds (S i) j (y-x) := by
  have he : y-x = z-x-(z-y) := by ring
  rw [he] at r ⊢
  exact h i (Nat.zero_le _) hi j k _ _ hk a b r

end
end ElevenPilot.Path
