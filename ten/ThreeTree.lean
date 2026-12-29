module
public import ThreeLeaf

@[expose] public section
/-!
# Adaptive splitting of the three boxes

Each internal node supplies two replacement box indices. We check
the coordinate inclusions explicitly. The bit stream controls the
proof search only, and its parse does not have to be canonical.
-/
namespace Twelve.Three
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def xSplit (w l r : Cell) : Bool :=
  decide (l.a ≤ w.a ∧ l.b ≤ w.b ∧ w.d ≤ l.d ∧ r.a ≤ l.c ∧
    r.b ≤ w.b ∧ w.c ≤ r.c ∧ w.d ≤ r.d)

theorem xSplit_or {w l r : Cell} {q : Square} (hw : Fits w q)
    (h : xSplit w l r = true) : Fits l q ∨ Fits r q := by
  simp only [xSplit,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hd,hc,ha',hb',hc'⟩ := h
  rcases le_total (100000*q.a) (l.c:ℝ) with ht|ht
  · exact .inl ⟨((Int.cast_le (R:=ℝ)).mpr ha).trans hw.1,
      ((Int.cast_le (R:=ℝ)).mpr hb).trans hw.2.1, ht,
      hw.2.2.2.trans ((Int.cast_le (R:=ℝ)).mpr hd)⟩
  · exact .inr ⟨((Int.cast_le (R:=ℝ)).mpr hc).trans ht,
      ((Int.cast_le (R:=ℝ)).mpr ha').trans hw.2.1,
      hw.2.2.1.trans ((Int.cast_le (R:=ℝ)).mpr hb'),
      hw.2.2.2.trans ((Int.cast_le (R:=ℝ)).mpr hc')⟩

def Cell.swap (w : Cell) : Cell := ⟨w.b,w.a,w.d,w.c⟩

def exactlySplit (d i l r : ℕ) : Bool :=
  let w := body (rows i)
  let a := body (rows l)
  let b := body (rows r)
  if d % 2 = 0 then xSplit w a b else xSplit w.swap a.swap b.swap

theorem split_or {d i l r : ℕ} {q : Square}
    (hw : Fits (body (rows i)) q) (h : exactlySplit d i l r = true) :
    Fits (body (rows l)) q ∨ Fits (body (rows r)) q := by
  unfold exactlySplit at h
  dsimp only at h
  split at h
  · exact xSplit_or hw h
  have hs (w : Cell) : Fits w.swap ⟨q.b,q.a,q.θ⟩ ↔ Fits w q :=
    ⟨fun e => ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩,fun e => ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩⟩
  simpa only [hs] using xSplit_or ((hs _).mpr hw) h

def Trip.atDir (v : Trip) (d : ℕ) : ℕ :=
  if d < 2 then v.x else if d < 4 then v.y else v.z

def Trip.rep (v : Trip) (d i : ℕ) : Trip :=
  if d < 2 then ⟨i,v.y,v.z⟩ else if d < 4 then ⟨v.x,i,v.z⟩ else ⟨v.x,v.y,i⟩

theorem merge {m v : Trip} (d l r : ℕ)
    (h : exactlySplit d (v.atDir d) l r = true)
    (hl : Closed m (v.rep d l)) (hr : Closed m (v.rep d r)) : Closed m v := by
  intro q q' q'' T e hq hq' hq''
  specialize hl q q' q'' T e
  specialize hr q q' q'' T e
  by_cases h1 : d < 2
  · simp only [Trip.atDir,Trip.rep, ite_eq_left h1] at h hl hr
    rcases split_or hq h with u|u
    · exact hl u hq' hq''
    · exact hr u hq' hq''
  by_cases h2 : d < 4
  · simp only [Trip.atDir,Trip.rep, ite_eq_right h1,ite_eq_left h2] at h hl hr
    rcases split_or hq' h with u|u
    · exact hl hq u hq''
    · exact hr hq u hq''
  · simp only [Trip.atDir,Trip.rep,ite_eq_right h1,ite_eq_right h2] at h hl hr
    rcases split_or hq'' h with u|u
    · exact hl hq hq' u
    · exact hr hq hq' u

def proofTree (m : Trip) : ℕ → Trip → ℕ → Bool
  | 0, _, _ => false
  | n+1, v, code =>
    let d := code &&& 7
    if d = 7 then terminal m v (code >>> 3) else
      let l := (code >>> 3) &&& 4095
      let r := (code >>> 15) &&& 4095
      let shift := (code >>> 27) &&& 131071
      exactlySplit d (v.atDir d) l r &&
        proofTree m n (v.rep d l) (code >>> 44) &&
        proofTree m n (v.rep d r) (code >>> (44+shift))

theorem closeTree (m v : Trip) (n code : ℕ)
    (h : proofTree m n v code = true) : Closed m v := by
  induction n generalizing v code with
  | zero => contradiction
  | succ n ih =>
    rw [proofTree] at h
    dsimp only at h
    split at h
    · exact terminal_sound h
    simp only [Bool.and_eq_true] at h
    exact merge _ _ _ h.1.1 (ih _ _ h.1.2) (ih _ _ h.2)
