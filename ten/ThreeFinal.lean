module
public import ThreeSearch

@[expose] public section
namespace Twelve.Three
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem all_triples (a b c : ℕ) (hs : a+b+c=7) (hab : a ≤ b) (hac : a < c) :
    Closed ⟨a,b,c⟩ root := by
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with rfl|rfl|rfl
  · have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hc : c=7 := by omega
      subst c
      exact node0
    · have hc : c=6 := by omega
      subst c
      exact node43
    · have hc : c=5 := by omega
      subst c
      exact node136
    · have hc : c=4 := by omega
      subst c
      exact node233
    · have hc : c=3 := by omega
      subst c
      exact node330
    · have hc : c=2 := by omega
      subst c
      exact node431
    · have hc : c=1 := by omega
      subst c
      exact node532
  · have hb : b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases hb with rfl|rfl|rfl|rfl
    · have hc : c=5 := by omega
      subst c
      exact node619
    · have hc : c=4 := by omega
      subst c
      exact node1516
    · have hc : c=3 := by omega
      subst c
      exact node2835
    · have hc : c=2 := by omega
      subst c
      exact node4204
  · have hb : b=2 := by omega
    rcases hb with rfl
    · have hc : c=3 := by omega
      subst c
      exact node5479

theorem triple_impossible : TripleTest := scene_reduction all_triples

theorem threeExcluded : TenMeasure.ThreeExcluded := reduction triple_impossible

end Twelve.Three
