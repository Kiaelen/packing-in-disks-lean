module
public import Pressure224Data

@[expose] public section

/- Range-split kernel verification of `table.verify` to bound peak memory per check. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem range_tail {p : ℕ → Bool} {n : ℕ} (k i : ℕ) (h : n ≤ i) :
    testRange (fun j => decide (n ≤ j) || p j) k i = true := by
  induction k generalizing i with
  | zero =>
    rw [testRange, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl h
  | succ k ih =>
    rw [testRange, ih i h, ih (i + 2^k) (Nat.le_trans h (Nat.le_add_right i (2^k))), Bool.true_and]

private def CohOK (k i : ℕ) : Prop :=
  testRange (fun j => decide (table.frame.n - 1 ≤ j) ||
    decide (table.frame.lower (j + 1) ≤ -table.frame.lower (table.frame.rev j))) k i = true

private theorem coh_split {d i : ℕ} (a : CohOK d i) (b : CohOK d (i + 2^d)) :
    CohOK (d + 1) i := by
  rw [CohOK, testRange, Bool.and_eq_true]
  exact ⟨a, b⟩

private theorem coh_8_0 : CohOK 8 0 := by unfold CohOK; decide +kernel
private theorem coh_8_256 : CohOK 8 256 := by unfold CohOK; decide +kernel
private theorem coh_9_0 : CohOK 9 0 := coh_split coh_8_0 coh_8_256
private theorem coh_8_512 : CohOK 8 512 := by unfold CohOK; decide +kernel
private theorem coh_8_768 : CohOK 8 768 := by unfold CohOK; decide +kernel
private theorem coh_9_512 : CohOK 9 512 := coh_split coh_8_512 coh_8_768
private theorem coh_10_0 : CohOK 10 0 := coh_split coh_9_0 coh_9_512
private theorem coh_8_1024 : CohOK 8 1024 := by unfold CohOK; decide +kernel
private theorem coh_8_1280 : CohOK 8 1280 := by unfold CohOK; decide +kernel
private theorem coh_9_1024 : CohOK 9 1024 := coh_split coh_8_1024 coh_8_1280
private theorem coh_8_1536 : CohOK 8 1536 := by unfold CohOK; decide +kernel
private theorem coh_8_1792 : CohOK 8 1792 := by unfold CohOK; decide +kernel
private theorem coh_9_1536 : CohOK 9 1536 := coh_split coh_8_1536 coh_8_1792
private theorem coh_10_1024 : CohOK 10 1024 := coh_split coh_9_1024 coh_9_1536
private theorem coh_11_0 : CohOK 11 0 := coh_split coh_10_0 coh_10_1024

private def LeafOK (k i : ℕ) : Prop :=
  testRange (fun j => decide (table.n ≤ j) || table.checkLeaf j) k i = true

private theorem leaf_split {d i : ℕ} (a : LeafOK d i) (b : LeafOK d (i + 2^d)) :
    LeafOK (d + 1) i := by
  rw [LeafOK, testRange, Bool.and_eq_true]
  exact ⟨a, b⟩

private theorem leaf_5_0 : LeafOK 5 0 := by unfold LeafOK; decide +kernel
private theorem leaf_5_32 : LeafOK 5 32 := by unfold LeafOK; decide +kernel
private theorem leaf_6_0 : LeafOK 6 0 := leaf_split leaf_5_0 leaf_5_32
private theorem leaf_5_64 : LeafOK 5 64 := by unfold LeafOK; decide +kernel
private theorem leaf_5_96 : LeafOK 5 96 := by unfold LeafOK; decide +kernel
private theorem leaf_6_64 : LeafOK 6 64 := leaf_split leaf_5_64 leaf_5_96
private theorem leaf_7_0 : LeafOK 7 0 := leaf_split leaf_6_0 leaf_6_64
private theorem leaf_5_128 : LeafOK 5 128 := by unfold LeafOK; decide +kernel
private theorem leaf_5_160 : LeafOK 5 160 := by unfold LeafOK; decide +kernel
private theorem leaf_6_128 : LeafOK 6 128 := leaf_split leaf_5_128 leaf_5_160
private theorem leaf_5_192 : LeafOK 5 192 := by unfold LeafOK; decide +kernel
private theorem leaf_5_224 : LeafOK 5 224 := by unfold LeafOK; decide +kernel
private theorem leaf_6_192 : LeafOK 6 192 := leaf_split leaf_5_192 leaf_5_224
private theorem leaf_7_128 : LeafOK 7 128 := leaf_split leaf_6_128 leaf_6_192
private theorem leaf_8_0 : LeafOK 8 0 := leaf_split leaf_7_0 leaf_7_128
private theorem leaf_5_256 : LeafOK 5 256 := by unfold LeafOK; decide +kernel
private theorem leaf_5_288 : LeafOK 5 288 := by unfold LeafOK; decide +kernel
private theorem leaf_6_256 : LeafOK 6 256 := leaf_split leaf_5_256 leaf_5_288
private theorem leaf_5_320 : LeafOK 5 320 := by unfold LeafOK; decide +kernel
private theorem leaf_5_352 : LeafOK 5 352 := by unfold LeafOK; decide +kernel
private theorem leaf_6_320 : LeafOK 6 320 := leaf_split leaf_5_320 leaf_5_352
private theorem leaf_7_256 : LeafOK 7 256 := leaf_split leaf_6_256 leaf_6_320
private theorem leaf_5_384 : LeafOK 5 384 := by unfold LeafOK; decide +kernel
private theorem leaf_5_416 : LeafOK 5 416 := by unfold LeafOK; decide +kernel
private theorem leaf_6_384 : LeafOK 6 384 := leaf_split leaf_5_384 leaf_5_416
private theorem leaf_5_448 : LeafOK 5 448 := by unfold LeafOK; decide +kernel
private theorem leaf_5_480 : LeafOK 5 480 := by unfold LeafOK; decide +kernel
private theorem leaf_6_448 : LeafOK 6 448 := leaf_split leaf_5_448 leaf_5_480
private theorem leaf_7_384 : LeafOK 7 384 := leaf_split leaf_6_384 leaf_6_448
private theorem leaf_8_256 : LeafOK 8 256 := leaf_split leaf_7_256 leaf_7_384
private theorem leaf_9_0 : LeafOK 9 0 := leaf_split leaf_8_0 leaf_8_256
private theorem leaf_5_512 : LeafOK 5 512 := by unfold LeafOK; decide +kernel
private theorem leaf_5_544 : LeafOK 5 544 := by unfold LeafOK; decide +kernel
private theorem leaf_6_512 : LeafOK 6 512 := leaf_split leaf_5_512 leaf_5_544
private theorem leaf_5_576 : LeafOK 5 576 := by unfold LeafOK; decide +kernel
private theorem leaf_5_608 : LeafOK 5 608 := by unfold LeafOK; decide +kernel
private theorem leaf_6_576 : LeafOK 6 576 := leaf_split leaf_5_576 leaf_5_608
private theorem leaf_7_512 : LeafOK 7 512 := leaf_split leaf_6_512 leaf_6_576
private theorem leaf_5_640 : LeafOK 5 640 := by unfold LeafOK; decide +kernel
private theorem leaf_5_672 : LeafOK 5 672 := by unfold LeafOK; decide +kernel
private theorem leaf_6_640 : LeafOK 6 640 := leaf_split leaf_5_640 leaf_5_672
private theorem leaf_5_704 : LeafOK 5 704 := by unfold LeafOK; decide +kernel
private theorem leaf_5_736 : LeafOK 5 736 := by unfold LeafOK; decide +kernel
private theorem leaf_6_704 : LeafOK 6 704 := leaf_split leaf_5_704 leaf_5_736
private theorem leaf_7_640 : LeafOK 7 640 := leaf_split leaf_6_640 leaf_6_704
private theorem leaf_8_512 : LeafOK 8 512 := leaf_split leaf_7_512 leaf_7_640
private theorem leaf_5_768 : LeafOK 5 768 := by unfold LeafOK; decide +kernel
private theorem leaf_5_800 : LeafOK 5 800 := by unfold LeafOK; decide +kernel
private theorem leaf_6_768 : LeafOK 6 768 := leaf_split leaf_5_768 leaf_5_800
private theorem leaf_5_832 : LeafOK 5 832 := by unfold LeafOK; decide +kernel
private theorem leaf_5_864 : LeafOK 5 864 := by unfold LeafOK; decide +kernel
private theorem leaf_6_832 : LeafOK 6 832 := leaf_split leaf_5_832 leaf_5_864
private theorem leaf_7_768 : LeafOK 7 768 := leaf_split leaf_6_768 leaf_6_832
private theorem leaf_5_896 : LeafOK 5 896 := by unfold LeafOK; decide +kernel
private theorem leaf_5_928 : LeafOK 5 928 := by unfold LeafOK; decide +kernel
private theorem leaf_6_896 : LeafOK 6 896 := leaf_split leaf_5_896 leaf_5_928
private theorem leaf_5_960 : LeafOK 5 960 := by unfold LeafOK; decide +kernel
private theorem leaf_5_992 : LeafOK 5 992 := by unfold LeafOK; decide +kernel
private theorem leaf_6_960 : LeafOK 6 960 := leaf_split leaf_5_960 leaf_5_992
private theorem leaf_7_896 : LeafOK 7 896 := leaf_split leaf_6_896 leaf_6_960
private theorem leaf_8_768 : LeafOK 8 768 := leaf_split leaf_7_768 leaf_7_896
private theorem leaf_9_512 : LeafOK 9 512 := leaf_split leaf_8_512 leaf_8_768
private theorem leaf_10_0 : LeafOK 10 0 := leaf_split leaf_9_0 leaf_9_512
private theorem leaf_5_1024 : LeafOK 5 1024 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1056 : LeafOK 5 1056 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1024 : LeafOK 6 1024 := leaf_split leaf_5_1024 leaf_5_1056
private theorem leaf_5_1088 : LeafOK 5 1088 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1120 : LeafOK 5 1120 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1088 : LeafOK 6 1088 := leaf_split leaf_5_1088 leaf_5_1120
private theorem leaf_7_1024 : LeafOK 7 1024 := leaf_split leaf_6_1024 leaf_6_1088
private theorem leaf_5_1152 : LeafOK 5 1152 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1184 : LeafOK 5 1184 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1152 : LeafOK 6 1152 := leaf_split leaf_5_1152 leaf_5_1184
private theorem leaf_5_1216 : LeafOK 5 1216 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1248 : LeafOK 5 1248 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1216 : LeafOK 6 1216 := leaf_split leaf_5_1216 leaf_5_1248
private theorem leaf_7_1152 : LeafOK 7 1152 := leaf_split leaf_6_1152 leaf_6_1216
private theorem leaf_8_1024 : LeafOK 8 1024 := leaf_split leaf_7_1024 leaf_7_1152
private theorem leaf_5_1280 : LeafOK 5 1280 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1312 : LeafOK 5 1312 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1280 : LeafOK 6 1280 := leaf_split leaf_5_1280 leaf_5_1312
private theorem leaf_5_1344 : LeafOK 5 1344 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1376 : LeafOK 5 1376 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1344 : LeafOK 6 1344 := leaf_split leaf_5_1344 leaf_5_1376
private theorem leaf_7_1280 : LeafOK 7 1280 := leaf_split leaf_6_1280 leaf_6_1344
private theorem leaf_5_1408 : LeafOK 5 1408 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1440 : LeafOK 5 1440 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1408 : LeafOK 6 1408 := leaf_split leaf_5_1408 leaf_5_1440
private theorem leaf_5_1472 : LeafOK 5 1472 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1504 : LeafOK 5 1504 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1472 : LeafOK 6 1472 := leaf_split leaf_5_1472 leaf_5_1504
private theorem leaf_7_1408 : LeafOK 7 1408 := leaf_split leaf_6_1408 leaf_6_1472
private theorem leaf_8_1280 : LeafOK 8 1280 := leaf_split leaf_7_1280 leaf_7_1408
private theorem leaf_9_1024 : LeafOK 9 1024 := leaf_split leaf_8_1024 leaf_8_1280
private theorem leaf_5_1536 : LeafOK 5 1536 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1568 : LeafOK 5 1568 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1536 : LeafOK 6 1536 := leaf_split leaf_5_1536 leaf_5_1568
private theorem leaf_5_1600 : LeafOK 5 1600 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1632 : LeafOK 5 1632 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1600 : LeafOK 6 1600 := leaf_split leaf_5_1600 leaf_5_1632
private theorem leaf_7_1536 : LeafOK 7 1536 := leaf_split leaf_6_1536 leaf_6_1600
private theorem leaf_5_1664 : LeafOK 5 1664 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1696 : LeafOK 5 1696 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1664 : LeafOK 6 1664 := leaf_split leaf_5_1664 leaf_5_1696
private theorem leaf_5_1728 : LeafOK 5 1728 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1760 : LeafOK 5 1760 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1728 : LeafOK 6 1728 := leaf_split leaf_5_1728 leaf_5_1760
private theorem leaf_7_1664 : LeafOK 7 1664 := leaf_split leaf_6_1664 leaf_6_1728
private theorem leaf_8_1536 : LeafOK 8 1536 := leaf_split leaf_7_1536 leaf_7_1664
private theorem leaf_5_1792 : LeafOK 5 1792 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1824 : LeafOK 5 1824 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1792 : LeafOK 6 1792 := leaf_split leaf_5_1792 leaf_5_1824
private theorem leaf_5_1856 : LeafOK 5 1856 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1888 : LeafOK 5 1888 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1856 : LeafOK 6 1856 := leaf_split leaf_5_1856 leaf_5_1888
private theorem leaf_7_1792 : LeafOK 7 1792 := leaf_split leaf_6_1792 leaf_6_1856
private theorem leaf_5_1920 : LeafOK 5 1920 := by unfold LeafOK; decide +kernel
private theorem leaf_5_1952 : LeafOK 5 1952 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1920 : LeafOK 6 1920 := leaf_split leaf_5_1920 leaf_5_1952
private theorem leaf_5_1984 : LeafOK 5 1984 := by unfold LeafOK; decide +kernel
private theorem leaf_5_2016 : LeafOK 5 2016 := by unfold LeafOK; decide +kernel
private theorem leaf_6_1984 : LeafOK 6 1984 := leaf_split leaf_5_1984 leaf_5_2016
private theorem leaf_7_1920 : LeafOK 7 1920 := leaf_split leaf_6_1920 leaf_6_1984
private theorem leaf_8_1792 : LeafOK 8 1792 := leaf_split leaf_7_1792 leaf_7_1920
private theorem leaf_9_1536 : LeafOK 9 1536 := leaf_split leaf_8_1536 leaf_8_1792
private theorem leaf_10_1024 : LeafOK 10 1024 := leaf_split leaf_9_1024 leaf_9_1536
private theorem leaf_11_0 : LeafOK 11 0 := leaf_split leaf_10_0 leaf_10_1024
private theorem leaf_tail : LeafOK 11 2048 :=
  range_tail (p := table.checkLeaf) (n := table.n) 11 2048 (Nat.le_refl 2048)
private theorem leaf_all : LeafOK 12 0 := leaf_split leaf_11_0 leaf_tail

private def TreeOK (k i : ℕ) : Prop :=
  testRange (fun j => decide (2 * table.n - 1 ≤ j) || table.checkTree (j + 1)) k i = true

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
private theorem tree_6_2048 : TreeOK 6 2048 := by unfold TreeOK; decide +kernel
private theorem tree_6_2112 : TreeOK 6 2112 := by unfold TreeOK; decide +kernel
private theorem tree_7_2048 : TreeOK 7 2048 := tree_split tree_6_2048 tree_6_2112
private theorem tree_6_2176 : TreeOK 6 2176 := by unfold TreeOK; decide +kernel
private theorem tree_6_2240 : TreeOK 6 2240 := by unfold TreeOK; decide +kernel
private theorem tree_7_2176 : TreeOK 7 2176 := tree_split tree_6_2176 tree_6_2240
private theorem tree_8_2048 : TreeOK 8 2048 := tree_split tree_7_2048 tree_7_2176
private theorem tree_6_2304 : TreeOK 6 2304 := by unfold TreeOK; decide +kernel
private theorem tree_6_2368 : TreeOK 6 2368 := by unfold TreeOK; decide +kernel
private theorem tree_7_2304 : TreeOK 7 2304 := tree_split tree_6_2304 tree_6_2368
private theorem tree_6_2432 : TreeOK 6 2432 := by unfold TreeOK; decide +kernel
private theorem tree_6_2496 : TreeOK 6 2496 := by unfold TreeOK; decide +kernel
private theorem tree_7_2432 : TreeOK 7 2432 := tree_split tree_6_2432 tree_6_2496
private theorem tree_8_2304 : TreeOK 8 2304 := tree_split tree_7_2304 tree_7_2432
private theorem tree_9_2048 : TreeOK 9 2048 := tree_split tree_8_2048 tree_8_2304
private theorem tree_6_2560 : TreeOK 6 2560 := by unfold TreeOK; decide +kernel
private theorem tree_6_2624 : TreeOK 6 2624 := by unfold TreeOK; decide +kernel
private theorem tree_7_2560 : TreeOK 7 2560 := tree_split tree_6_2560 tree_6_2624
private theorem tree_6_2688 : TreeOK 6 2688 := by unfold TreeOK; decide +kernel
private theorem tree_6_2752 : TreeOK 6 2752 := by unfold TreeOK; decide +kernel
private theorem tree_7_2688 : TreeOK 7 2688 := tree_split tree_6_2688 tree_6_2752
private theorem tree_8_2560 : TreeOK 8 2560 := tree_split tree_7_2560 tree_7_2688
private theorem tree_6_2816 : TreeOK 6 2816 := by unfold TreeOK; decide +kernel
private theorem tree_6_2880 : TreeOK 6 2880 := by unfold TreeOK; decide +kernel
private theorem tree_7_2816 : TreeOK 7 2816 := tree_split tree_6_2816 tree_6_2880
private theorem tree_6_2944 : TreeOK 6 2944 := by unfold TreeOK; decide +kernel
private theorem tree_6_3008 : TreeOK 6 3008 := by unfold TreeOK; decide +kernel
private theorem tree_7_2944 : TreeOK 7 2944 := tree_split tree_6_2944 tree_6_3008
private theorem tree_8_2816 : TreeOK 8 2816 := tree_split tree_7_2816 tree_7_2944
private theorem tree_9_2560 : TreeOK 9 2560 := tree_split tree_8_2560 tree_8_2816
private theorem tree_10_2048 : TreeOK 10 2048 := tree_split tree_9_2048 tree_9_2560
private theorem tree_6_3072 : TreeOK 6 3072 := by unfold TreeOK; decide +kernel
private theorem tree_6_3136 : TreeOK 6 3136 := by unfold TreeOK; decide +kernel
private theorem tree_7_3072 : TreeOK 7 3072 := tree_split tree_6_3072 tree_6_3136
private theorem tree_6_3200 : TreeOK 6 3200 := by unfold TreeOK; decide +kernel
private theorem tree_6_3264 : TreeOK 6 3264 := by unfold TreeOK; decide +kernel
private theorem tree_7_3200 : TreeOK 7 3200 := tree_split tree_6_3200 tree_6_3264
private theorem tree_8_3072 : TreeOK 8 3072 := tree_split tree_7_3072 tree_7_3200
private theorem tree_6_3328 : TreeOK 6 3328 := by unfold TreeOK; decide +kernel
private theorem tree_6_3392 : TreeOK 6 3392 := by unfold TreeOK; decide +kernel
private theorem tree_7_3328 : TreeOK 7 3328 := tree_split tree_6_3328 tree_6_3392
private theorem tree_6_3456 : TreeOK 6 3456 := by unfold TreeOK; decide +kernel
private theorem tree_6_3520 : TreeOK 6 3520 := by unfold TreeOK; decide +kernel
private theorem tree_7_3456 : TreeOK 7 3456 := tree_split tree_6_3456 tree_6_3520
private theorem tree_8_3328 : TreeOK 8 3328 := tree_split tree_7_3328 tree_7_3456
private theorem tree_9_3072 : TreeOK 9 3072 := tree_split tree_8_3072 tree_8_3328
private theorem tree_6_3584 : TreeOK 6 3584 := by unfold TreeOK; decide +kernel
private theorem tree_6_3648 : TreeOK 6 3648 := by unfold TreeOK; decide +kernel
private theorem tree_7_3584 : TreeOK 7 3584 := tree_split tree_6_3584 tree_6_3648
private theorem tree_6_3712 : TreeOK 6 3712 := by unfold TreeOK; decide +kernel
private theorem tree_6_3776 : TreeOK 6 3776 := by unfold TreeOK; decide +kernel
private theorem tree_7_3712 : TreeOK 7 3712 := tree_split tree_6_3712 tree_6_3776
private theorem tree_8_3584 : TreeOK 8 3584 := tree_split tree_7_3584 tree_7_3712
private theorem tree_6_3840 : TreeOK 6 3840 := by unfold TreeOK; decide +kernel
private theorem tree_6_3904 : TreeOK 6 3904 := by unfold TreeOK; decide +kernel
private theorem tree_7_3840 : TreeOK 7 3840 := tree_split tree_6_3840 tree_6_3904
private theorem tree_6_3968 : TreeOK 6 3968 := by unfold TreeOK; decide +kernel
private theorem tree_6_4032 : TreeOK 6 4032 := by unfold TreeOK; decide +kernel
private theorem tree_7_3968 : TreeOK 7 3968 := tree_split tree_6_3968 tree_6_4032
private theorem tree_8_3840 : TreeOK 8 3840 := tree_split tree_7_3840 tree_7_3968
private theorem tree_9_3584 : TreeOK 9 3584 := tree_split tree_8_3584 tree_8_3840
private theorem tree_10_3072 : TreeOK 10 3072 := tree_split tree_9_3072 tree_9_3584
private theorem tree_11_2048 : TreeOK 11 2048 := tree_split tree_10_2048 tree_10_3072
private theorem tree_12_0 : TreeOK 12 0 := tree_split tree_11_0 tree_11_2048

theorem checked : table.verify = true := by
  rw [Ledger.verify, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Panel.coherent, Bool.and_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    change CohOK 11 0
    exact coh_11_0
  · change LeafOK 12 0
    exact leaf_all
  · change TreeOK 12 0
    exact tree_12_0

end ElevenPilot.Pressure.Pressure224
