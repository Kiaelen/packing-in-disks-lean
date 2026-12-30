module
public import RimStage
public import Soft233Scheme
public import Out233Cuts
@[expose] public section

/- Range-split kernel verification of `Rim.valid` to bound peak memory per check. -/
namespace ElevenPilot.Pressure.Rim
set_option maxHeartbeats 800000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem range_tail {p : ℕ → Bool} {n : ℕ} (k i : ℕ) (h : n ≤ i) :
    testRange (fun j => decide (n ≤ j) || p j) k i = true := by
  induction k generalizing i with
  | zero =>
    rw [testRange, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl h
  | succ k ih =>
    rw [testRange, ih i h, ih (i + 2^k) (Nat.le_trans h (Nat.le_add_right i (2^k))), Bool.true_and]

private def GlueOK (k i : ℕ) : Prop :=
  testRange (fun j => decide (Soft233.table.n ≤ j) || glue Soft233.table Out233.table j) k i = true

private theorem glue_split {d i : ℕ} (a : GlueOK d i) (b : GlueOK d (i + 2^d)) :
    GlueOK (d + 1) i := by
  rw [GlueOK, testRange, Bool.and_eq_true]
  exact ⟨a, b⟩

private theorem glue_8_0 : GlueOK 8 0 := by unfold GlueOK; decide +kernel
private theorem glue_8_256 : GlueOK 8 256 := by unfold GlueOK; decide +kernel
private theorem glue_9_0 : GlueOK 9 0 := glue_split glue_8_0 glue_8_256
private theorem glue_8_512 : GlueOK 8 512 := by unfold GlueOK; decide +kernel
private theorem glue_8_768 : GlueOK 8 768 := by unfold GlueOK; decide +kernel
private theorem glue_9_512 : GlueOK 9 512 := glue_split glue_8_512 glue_8_768
private theorem glue_10_0 : GlueOK 10 0 := glue_split glue_9_0 glue_9_512
private theorem glue_tail : GlueOK 10 1024 :=
  range_tail (p := glue Soft233.table Out233.table) (n := Soft233.table.n) 10 1024 (Nat.le_refl 1024)
private theorem glue_all : GlueOK 11 0 := glue_split glue_10_0 glue_tail

private def TreeOK (k i : ℕ) : Prop :=
  testRange (fun j => decide (2 * Out233.table.n - 1 ≤ j) || Out233.table.checkTree (j + 1)) k i = true

private theorem tree_split {d i : ℕ} (a : TreeOK d i) (b : TreeOK d (i + 2^d)) :
    TreeOK (d + 1) i := by
  rw [TreeOK, testRange, Bool.and_eq_true]
  exact ⟨a, b⟩

private theorem tree_6_0 : TreeOK 6 0 := by unfold TreeOK; decide +kernel
private theorem tree_6_64 : TreeOK 6 64 := by unfold TreeOK; decide +kernel
private theorem tree_7_0 : TreeOK 7 0 := tree_split tree_6_0 tree_6_64
private theorem tree_6_128 : TreeOK 6 128 := by unfold TreeOK; decide +kernel
private theorem tree_6_192 : TreeOK 6 192 := by unfold TreeOK; decide +kernel
private theorem tree_7_128 : TreeOK 7 128 := tree_split tree_6_128 tree_6_192
private theorem tree_8_0 : TreeOK 8 0 := tree_split tree_7_0 tree_7_128
private theorem tree_6_256 : TreeOK 6 256 := by unfold TreeOK; decide +kernel
private theorem tree_6_320 : TreeOK 6 320 := by unfold TreeOK; decide +kernel
private theorem tree_7_256 : TreeOK 7 256 := tree_split tree_6_256 tree_6_320
private theorem tree_6_384 : TreeOK 6 384 := by unfold TreeOK; decide +kernel
private theorem tree_6_448 : TreeOK 6 448 := by unfold TreeOK; decide +kernel
private theorem tree_7_384 : TreeOK 7 384 := tree_split tree_6_384 tree_6_448
private theorem tree_8_256 : TreeOK 8 256 := tree_split tree_7_256 tree_7_384
private theorem tree_9_0 : TreeOK 9 0 := tree_split tree_8_0 tree_8_256
private theorem tree_6_512 : TreeOK 6 512 := by unfold TreeOK; decide +kernel
private theorem tree_6_576 : TreeOK 6 576 := by unfold TreeOK; decide +kernel
private theorem tree_7_512 : TreeOK 7 512 := tree_split tree_6_512 tree_6_576
private theorem tree_6_640 : TreeOK 6 640 := by unfold TreeOK; decide +kernel
private theorem tree_6_704 : TreeOK 6 704 := by unfold TreeOK; decide +kernel
private theorem tree_7_640 : TreeOK 7 640 := tree_split tree_6_640 tree_6_704
private theorem tree_8_512 : TreeOK 8 512 := tree_split tree_7_512 tree_7_640
private theorem tree_6_768 : TreeOK 6 768 := by unfold TreeOK; decide +kernel
private theorem tree_6_832 : TreeOK 6 832 := by unfold TreeOK; decide +kernel
private theorem tree_7_768 : TreeOK 7 768 := tree_split tree_6_768 tree_6_832
private theorem tree_6_896 : TreeOK 6 896 := by unfold TreeOK; decide +kernel
private theorem tree_6_960 : TreeOK 6 960 := by unfold TreeOK; decide +kernel
private theorem tree_7_896 : TreeOK 7 896 := tree_split tree_6_896 tree_6_960
private theorem tree_8_768 : TreeOK 8 768 := tree_split tree_7_768 tree_7_896
private theorem tree_9_512 : TreeOK 9 512 := tree_split tree_8_512 tree_8_768
private theorem tree_10_0 : TreeOK 10 0 := tree_split tree_9_0 tree_9_512
private theorem tree_6_1024 : TreeOK 6 1024 := by unfold TreeOK; decide +kernel
private theorem tree_6_1088 : TreeOK 6 1088 := by unfold TreeOK; decide +kernel
private theorem tree_7_1024 : TreeOK 7 1024 := tree_split tree_6_1024 tree_6_1088
private theorem tree_6_1152 : TreeOK 6 1152 := by unfold TreeOK; decide +kernel
private theorem tree_6_1216 : TreeOK 6 1216 := by unfold TreeOK; decide +kernel
private theorem tree_7_1152 : TreeOK 7 1152 := tree_split tree_6_1152 tree_6_1216
private theorem tree_8_1024 : TreeOK 8 1024 := tree_split tree_7_1024 tree_7_1152
private theorem tree_6_1280 : TreeOK 6 1280 := by unfold TreeOK; decide +kernel
private theorem tree_6_1344 : TreeOK 6 1344 := by unfold TreeOK; decide +kernel
private theorem tree_7_1280 : TreeOK 7 1280 := tree_split tree_6_1280 tree_6_1344
private theorem tree_6_1408 : TreeOK 6 1408 := by unfold TreeOK; decide +kernel
private theorem tree_6_1472 : TreeOK 6 1472 := by unfold TreeOK; decide +kernel
private theorem tree_7_1408 : TreeOK 7 1408 := tree_split tree_6_1408 tree_6_1472
private theorem tree_8_1280 : TreeOK 8 1280 := tree_split tree_7_1280 tree_7_1408
private theorem tree_9_1024 : TreeOK 9 1024 := tree_split tree_8_1024 tree_8_1280
private theorem tree_6_1536 : TreeOK 6 1536 := by unfold TreeOK; decide +kernel
private theorem tree_6_1600 : TreeOK 6 1600 := by unfold TreeOK; decide +kernel
private theorem tree_7_1536 : TreeOK 7 1536 := tree_split tree_6_1536 tree_6_1600
private theorem tree_6_1664 : TreeOK 6 1664 := by unfold TreeOK; decide +kernel
private theorem tree_6_1728 : TreeOK 6 1728 := by unfold TreeOK; decide +kernel
private theorem tree_7_1664 : TreeOK 7 1664 := tree_split tree_6_1664 tree_6_1728
private theorem tree_8_1536 : TreeOK 8 1536 := tree_split tree_7_1536 tree_7_1664
private theorem tree_6_1792 : TreeOK 6 1792 := by unfold TreeOK; decide +kernel
private theorem tree_6_1856 : TreeOK 6 1856 := by unfold TreeOK; decide +kernel
private theorem tree_7_1792 : TreeOK 7 1792 := tree_split tree_6_1792 tree_6_1856
private theorem tree_6_1920 : TreeOK 6 1920 := by unfold TreeOK; decide +kernel
private theorem tree_6_1984 : TreeOK 6 1984 := by unfold TreeOK; decide +kernel
private theorem tree_7_1920 : TreeOK 7 1920 := tree_split tree_6_1920 tree_6_1984
private theorem tree_8_1792 : TreeOK 8 1792 := tree_split tree_7_1792 tree_7_1920
private theorem tree_9_1536 : TreeOK 9 1536 := tree_split tree_8_1536 tree_8_1792
private theorem tree_10_1024 : TreeOK 10 1024 := tree_split tree_9_1024 tree_9_1536
private theorem tree_11_0 : TreeOK 11 0 := tree_split tree_10_0 tree_10_1024

theorem checked : valid Soft233.table Out233.table = true := by
  rw [valid, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
  · change GlueOK 11 0
    exact glue_all
  · change TreeOK 11 0
    exact tree_11_0

end ElevenPilot.Pressure.Rim
