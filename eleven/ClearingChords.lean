module
public import ClearingAffine
public import ClearingPrices
public import ClearingRates

@[expose] public section
namespace ElevenPilot.Clearing.Discount
open Real Twelve
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 1536

variable {B : Domain} {F : Sites}

private theorem bounds (h : Located B F) {l r w u : ℤ}
    (ok : l ≤ (B 6).y ∧ (B 6).Y ≤ r ∧ w ≤ (B 0).y ∧ (B 0).Y ≤ u) :
    (l:ℝ) ≤ 1000000*(F 6).b ∧ 1000000*(F 6).b ≤ r ∧
    (w:ℝ) ≤ 1000000*(F 0).b ∧ 1000000*(F 0).b ≤ u :=
  ⟨(Int.cast_le.mpr ok.1).trans (h 6).y,
   (h 6).Y.trans (Int.cast_le.mpr ok.2.1),
   (Int.cast_le.mpr ok.2.2.1).trans (h 0).y,
   (h 0).Y.trans (Int.cast_le.mpr ok.2.2.2)⟩

private theorem seamRange (h : Located B F)
    (ok : 290000 ≤ (B 6).y ∧ (B 6).Y ≤ 625000 ∧
         -560000 ≤ (B 0).y ∧ (B 0).Y ≤ -470000) :
    Short.Seams.Range (F 6).b (-(F 0).b) := by
  have k := bounds h ok
  push_cast at k
  constructor <;> linarith only [k]

private theorem cost {i : ℕ} (hp : Prices F) (h : Located B F)
    (hi : i<4) (ok : allowed i B=true) :
    (terms i).left.rate (F 6).b + (terms i).right.rate (-(F 0).b) -
      ((terms i).fee:ℝ)/100000000 ≤ π+(F 0).θ-(F 6).θ := by
  interval_cases i
  · have k : (B 0).Y ≤ -340000 := by simpa [allowed] using ok
    have t := (h 0).Y.trans (Int.cast_le (R:=ℝ) |>.mpr k)
    norm_num [Short.localY] at t
    have r := hp.wide (by linarith only [t])
    norm_num [terms,Bend.rate,Short.Wide.cost,Short.Wide.incoming,Short.Wide.outgoing,
      sub_eq_add_neg] at r ⊢
    exact r
  · have r := hp.seams (seamRange h (by simpa [allowed] using ok))
    norm_num [terms,Bend.rate,Short.Seams.cost,Short.Seams.incoming,Short.Seams.outgoing,
      sub_eq_add_neg] at r ⊢
    refine le_trans ?_ r
    exact add_le_add (add_le_add (add_le_add (min_le_min (le_max_left _ _) le_rfl)
      le_rfl) le_rfl) le_rfl
  · have r := hp.seams (seamRange h (by simpa [allowed] using ok))
    norm_num [terms,Bend.rate,Short.Seams.cost,Short.Seams.incoming,Short.Seams.outgoing,
      sub_eq_add_neg] at r ⊢
    refine le_trans ?_ r
    exact add_le_add (add_le_add (add_le_add (min_le_min (le_max_right _ _) le_rfl)
      le_rfl) le_rfl) le_rfl
  · have k : 360000 ≤ (B 6).y ∧ (B 6).Y ≤ 410000 ∧ -560000 ≤ (B 0).y ∧
        (B 0).Y ≤ -520000 := by simpa [allowed] using ok
    have t := bounds h k
    push_cast at t
    have r := hp.sharp (by constructor <;> linarith only [t])
    norm_num [terms,Bend.rate,Short.Local.cost,Short.Local.incoming,Short.Local.outgoing] at r ⊢
    linarith only [r]

theorem sound {d : Discount} {i : ℕ} (hp : Prices F) (h : Located B F)
    (ok : d.valid i B=true) : (d.row i).Holds F := by
  obtain ⟨hi,r,u,v⟩ := of_decide_eq_true ok
  have left := Bend.sound (x:=(F 6).b) (h 6).y (h 6).Y u
  have right := Bend.sound (x:= -(F 0).b) (l:= -(B 0).Y) (u:= -(B 0).y)
    (by rw [Int.cast_neg,mul_neg];exact neg_le_neg (h 0).Y)
    (by rw [Int.cast_neg,mul_neg];exact neg_le_neg (h 0).y) v
  have price := cost hp h hi r
  rw [row,Row.Holds,Row.pair_value]
  unfold Weight.value Short.localY rot
  push_cast
  linarith only [left,right,price,pi_lt_d20]

end
end ElevenPilot.Clearing.Discount
