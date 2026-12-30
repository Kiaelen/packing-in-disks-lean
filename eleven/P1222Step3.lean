module
public import PackedRows
public import P1222State2
public import P1222State3
public import X1222Tiles

@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
def p3_0 (i : ℕ) : ℕ :=
  let x : ℕ := 0xe000000000000000000001a54929000000000000000000000a000000000000000000001230d4100000000000000000000060000000000000000000009ab6d100000000000000000000020000000000000000000001cf2b9
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a3_0 : advance v2_0 v3_0 m2_01 m2_02 m2_03 v2_1.size v2_2.size v2_3.size p3_0=true := by decide +kernel
def p3_1 (i : ℕ) : ℕ :=
  let x : ℕ := 0xe000000000000000000001a54929000000000000000000000a000000000000000000001230d4100000000000000000000060000000000000000000009ab6d100000000000000000000020000000000000000000001cf2b9
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a3_1 : advance v2_1 v3_1 m2_10 m2_12 m2_13 v2_0.size v2_2.size v2_3.size p3_1=true := by decide +kernel
def p3_2 (i : ℕ) : ℕ :=
  let x : ℕ := 0xe000000000000000000001a54929000000000000000000000a000000000000000000001230d4100000000000000000000060000000000000000000009ab6d100000000000000000000020000000000000000000001cf2b9
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a3_2 : advance v2_2 v3_2 m2_20 m2_21 m2_23 v2_0.size v2_1.size v2_3.size p3_2=true := by decide +kernel
def p3_3 (i : ℕ) : ℕ :=
  let x : ℕ := 0xe000000000000000000001a54929000000000000000000000a000000000000000000001230d4100000000000000000000060000000000000000000009ab6d100000000000000000000020000000000000000000001cf2b9
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a3_3 : advance v2_3 v3_3 m2_30 m2_31 m2_32 v2_0.size v2_1.size v2_2.size p3_3=true := by decide +kernel
def s3_02 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,143,143,[0x8b3f000065415b895b895d6d56555a52565556558701000000008530896291a08b3f8b3f00000009646d5c625fd75b8956c35a1e5e3f56dc002b00118003967f907000020011800464985c62697f697f56c359af697f5e3f000800148003959089628962959095900000000700086a9761066106621858a15f6f58a158a1826d00110033800380038bbc8b128003000072fe6a976d916a7f6533687064df644b842381cf00000000873e9008870380030000000569af61060019001180035fc5689158a1000300128003967f80038003967f967f00006dd66370667e667e58a161d1697f5fd70000000000008b3f85308c73861986190000000300040006001a,0x68705fe2630a5ff15a0b5de25a515a5a8fdd8c0600000000916d9a96920b])
def s3_03 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x6574063df0697f0697f05f3405a990697f05e3f⟩) else (⟨0x0,0x60a305e3f0697f0697f051a40560c0697f05e3f⟩)) else (if i < 3 then (⟨0x0,0x68a50603706574060a505bc705e1005a6c05a8d⟩) else (⟨0x0,0x603705e3f063df05e3f0594d055a9052ba0589f⟩))) else (if i < 6 then (if i < 5 then (⟨0x0,0x5a87052b90697f0697f052cb04fd80697f05e3f⟩) else (⟨0x0,0x5a8d0589f05e3f05e3f053f404fff05e3f052ff⟩)) else (if i < 7 then (⟨0x0,0x5bc30594d05f3405200054e2050cd052ff053f4⟩) else (⟨0xa4f60000000000,0x5e10055a905a99055d5050c70538204f0504ffe⟩)))
def s3_12 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,102,143,[0x1080088b1088c7878d87678d3795a58da79274000800238009829d864d859f7f468b3f8d378b3f90df00000009000a0010800887998c348b3f967f90df92740006001180030013800882807f068b3f967f8b3f8da4000600368003000700080002002380087dcd81e280f47fff864d88c77efe8c34000077a1000a0011800780827db17cfe7ca882a98b108310879900000005000a001080087cd87fcb8b3f967f7fc58781967f967f00080001800800007ce380f47fff8b3f859e878d8b3f8b3f0000000300040006000d])
def s3_13 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,135,143,[0x957091f791d891b797979ffe960c8dba000056b6582e56b65bea0015003680048b560001001080038dba97978f188dba0000000956b656b6591a591a00000000000c001280048cd7967f00020011800556b656b666dc63e1000400478003000f800493778dba8dba934693460000000700085c2a5c2a5e3f5e3f000c000180030000870182488248824888d892288a6d88d800006d9664ad5e3f62e15fcb6301000000008ae28472874b87008ce295708ce788d800000005001c0011800666780000870183c38b3f967f88d891df967f967f00005c2a5c2a645a645a00000000697f0000875a83c383dc8b3f8963914b88d88cd70000000300040006001f,0x63085a0156b657ff5329582d0000])
def s3_20 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,141,143,[0x72fe69af6dd600008c0600120011800481cf000000005fe25b895c625c6261066a976106637000000009000d0001800500008b3f0000630a5b895fd7697f61066d9100090011800300008530967f959000000000967f8b3f5ff15d6d5b89697f62186a7f667e667e000000070008916d8962907089628003873e800385305a0b565556c356c358a1653358a158a100009a9691a0896289628bbc900880038c735de25a525a1e59af5f6f68705fc561d100000005920b0037001180038b128703967f86195a5156555e3f697f58a164df6891697f00008b3f8b3f9590959080038003967f86195a5a565556dc5e3f58a1644b58a15fd700000003000400060021,0x8fdd870100000000826d84230000000068706541646d64986a97])
def s3_21 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x9274090df0967f0967f08c34087990967f08b3f⟩) else (⟨0x0,0x8da708b3f0967f0967f07efe083100967f08b3f⟩)) else (if i < 3 then (⟨0x0,0x95a508d370927408da4088c708b10087810878d⟩) else (⟨0x0,0x8d3708b3f090df08b3f0864d082a907fc50859e⟩))) else (if i < 6 then (if i < 5 then (⟨0x0,0x876707f460967f0967f07fff07ca80967f08b3f⟩) else (⟨0x0,0x878d0859f08b3f08b3f080f407cfe08b3f07fff⟩)) else (if i < 7 then (⟨0x0,0x88c70864d08c3407f06081e207db107fcb080f4⟩) else (⟨0x77a10000000000,0x8b100829d087990828007dcd0808207cd807ce3⟩)))
def s3_23 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,102,143,[0x1080088b1088c7878d877e8d3795a58d9692740008002380098282864d859e7f288b3f8d378b3f90df00000009000a0010800887998c348b3f967f90df92740006001180030013800882be7ed28b3f967f8b3f8d9d000600368003000700080002002380087dcd81e180f07e41864d88c77bc28c34000077e8000a0011800780827dcd7cf67ce582948b1082cd879900000005000a001080087b847ce08b3f967f7f288778967f967f00080001800800007cff80f47fff8b3f859f878d8b3f8b3f0000000300040006000d])
def s3_30 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,102,143,[0x1080085e105bc35a8d5a87603768a560a3657400080023800955a9594d589f52b95e3f60375e3f63df00000009000a001080085a995f345e3f697f63df65740006001180030013800855d552005e3f697f5e3f60a50006003680030007000800020023800850c754e253f452cb594d5bc751a45f340000a4f6000a00118007538250cd4fff4fd855a95e10560c5a9900000005000a001080084f0552ff5e3f697f52ba5a6c697f697f00080001800800004ffe53f452ff5e3f589f5a8d5e3f5e3f0000000300040006000d])
def s3_31 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,141,143,[0x6d9600010011800391f70001003e80038248847283c383c35a01582e56b656b65c2a64ad5c2a5c2a0000000991d800008cd700008248874b8b3f83dc56b656b6591a66dc5e3f5e3f001c0011800391b70000967f937782488700967f8b3f57ff5bea591a63e15e3f62e1645a645a0000000700080013001280038dba88d88ce288d8896353290006001180045fcb0001000c80039ffe97978dba8dba9228957091df914b582d00090026800463010001001d80030005960c8f18934693468a6d8ce7967f88d8000900128003697f000000006678697f00008dba8dba9346934688d888d8967f8cd7000e000480035e3f00010001800400000003000400060004,0x95708b560000000087018ae28701875a630856b6000a00118003])
def s3_32 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x9274090df0967f0967f08c34087990967f08b3f⟩) else (⟨0x0,0x8d9608b3f0967f0967f07bc2082cd0967f08b3f⟩)) else (if i < 3 then (⟨0x0,0x95a508d370927408d9d088c708b10087780878d⟩) else (⟨0x0,0x8d3708b3f090df08b3f0864d0829407f280859f⟩))) else (if i < 6 then (if i < 5 then (⟨0x0,0x877e07f280967f0967f07e4107ce50967f08b3f⟩) else (⟨0x0,0x878d0859e08b3f08b3f080f007cf608b3f07fff⟩)) else (if i < 7 then (⟨0x0,0x88c70864d08c3407ed2081e107dcd07ce0080f4⟩) else (⟨0x77e80000000000,0x8b100828208799082be07dcd0808207b8407cff⟩)))
theorem d3_01a0 : PairSpan v3_0 v3_1 m2_01 m3_01 m3_10 1 0 8 := verifyPairs (by decide +kernel)
theorem d3_02a0 : PairSpan v3_0 v3_2 m2_02 s3_02 s3_20 3 0 8 := verifyPairs (by decide +kernel)
theorem d3_03a0 : PairSpan v3_0 v3_3 m2_03 s3_03 s3_30 5 0 8 := verifyPairs (by decide +kernel)
theorem d3_12a0 : PairSpan v3_1 v3_2 m2_12 s3_12 s3_21 2 0 8 := verifyPairs (by decide +kernel)
theorem d3_13a0 : PairSpan v3_1 v3_3 m2_13 s3_13 s3_31 4 0 8 := verifyPairs (by decide +kernel)
theorem d3_23a0 : PairSpan v3_2 v3_3 m2_23 s3_23 s3_32 2 0 8 := verifyPairs (by decide +kernel)
def s3_02_0 (i : ℕ) : Row := packedRows%(i,s3_02 i,8,112,111,[0x68705fe2630a5ff15a0b5de25a515a5a8fdd8c0600000000916d9a96920b9891000065415b895b895d6d56555a525655565587010000893c8530896291a08b3f93f600000009646d5c625fd75b8956c35a1e5e3f56dc8e9090258f26967f94d0996b95909a0d00000001000700086a9761066106621858a15f6f58a158a1826d00008533000080038bbc8b128fe3000072fe6a976d916a7f6533687064df644b842381cf00000000873e900887038db60000000500016dd66370667e667e58a161d1697f5fd7000083c383e68b3f89638c7386198ecd0000000300040006006f])
def ch3_0_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x0)) else (if i < 3 then (0x1) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x1c0300500600800006)) else (if i < 7 then (0x1400002) else (0x1)))
theorem t3_02_0a0 : LiftSpan m3_01 s3_21 s3_02 s3_02_0 8 0 8 := verifyLift ch3_0_0 (by decide +kernel)
def s3_20_0 (i : ℕ) : Row := packedRows%(i,s3_20 i,8,112,111,[0x8fdd87018e900000826d84230000000068706541646d64986a9772fe69af6dd600008c06000090250000000081cf000083c35fe25b895c625c6261066a9761066370000000090000893c8f260000853300008b3f83e6630a5b895fd7697f61066d91667e667e0000000100070008916d896294d089628003873e800389635a0b565556c356c358a1653358a158a100009a9691a0996b89628bbc900880038c735de25a525a1e59af5f6f68705fc561d1000000050001989193f69a0d95908fe38db6967f8ecd5a5a565556dc5e3f58a1644b58a15fd70000000300040006006f])
def ch3_0_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1c0300500600800006) else (0x0)) else (if i < 3 then (0x2801) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x600a00c00004)) else (if i < 7 then (0x1400002) else (0x2801)))
theorem t3_20_0a0 : LiftSpan s3_21 m3_01 s3_20 s3_20_0 8 0 8 := verifyLift ch3_0_2 (by decide +kernel)
def ch3_1_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x0)) else (if i < 3 then (0x0) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0xa00c00003)) else (if i < 7 then (0x1400002) else (0x0)))
theorem t3_02_1a0 : LiftSpan s3_03 s3_23 s3_02_0 m3_02 8 0 8 := verifyLift ch3_1_0 (by decide +kernel)
def ch3_1_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x0)) else (if i < 3 then (0x0) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x600a00c00004)) else (if i < 7 then (0x1) else (0x0)))
theorem t3_20_1a0 : LiftSpan s3_23 s3_03 s3_20_0 m3_20 8 0 8 := verifyLift ch3_1_2 (by decide +kernel)
def s3_03_2 (i : ℕ) : Row := if i < 4 then (s3_03 i) else (if i < 6 then (if i < 5 then (s3_03 i) else (⟨0x9b4c00000,0x5a8d0589f05e3f05e3f053f404fff05e3f052ff⟩)) else (s3_03 i))
def ch3_2_0 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0x801)) else (0x0))
theorem t3_03_2a0 : LiftSpan m3_01 s3_31 s3_03 s3_03_2 8 0 8 := verifyLift ch3_2_0 (by decide +kernel)
def s3_30_2 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (s3_30 i) else (⟨0x4f05052ff05e3f0697f052ba05a6c0697f0697f,0x9b4c0000000000000000000000000⟩)) else (s3_30 i)) else (s3_30 i)
def ch3_2_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x0) else (0x2801)) else (0x0)) else (0x0)
theorem t3_30_2a0 : LiftSpan s3_31 m3_01 s3_30 s3_30_2 8 0 8 := verifyLift ch3_2_3 (by decide +kernel)
def ch3_3_0 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0x1)) else (0x0))
theorem t3_03_3a0 : LiftSpan m3_02 s3_32 s3_03_2 m3_03 8 0 8 := verifyLift ch3_3_0 (by decide +kernel)
def ch3_3_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x2801) else (0x0)) else (0x0)) else (0x0)
theorem t3_30_3a0 : LiftSpan s3_32 m3_02 s3_30_2 m3_30 8 0 8 := verifyLift ch3_3_3 (by decide +kernel)
def ch3_4_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1402002) else (0x0)) else (0x0)) else (0x0)
theorem t3_12_4a0 : LiftSpan m3_10 m3_20 s3_12 m3_12 8 0 8 := verifyLift ch3_4_1 (by decide +kernel)
def ch3_4_2 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (0x1) else (0x0))
theorem t3_21_4a0 : LiftSpan m3_20 m3_10 s3_21 m3_21 8 0 8 := verifyLift ch3_4_2 (by decide +kernel)
def s3_13_5 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x875a083c3083dc08b3f089630914b088d808cd7,0x5c2a05c2a06d0d0645a00000000000697f06226⟩) else (s3_13 i)) else (if i < 3 then (⟨0x8ae2084720874b0870008ce20957008ce7088d8,0x6d96064ad06b4a062e105fcb063010000006009⟩) else (s3_13 i))) else (if i < 6 then (if i < 5 then (s3_13 i) else (⟨0x8cd70967f08dba08dba0934609346,0x56b6056b6061cd0591a000000000005e3f056e6⟩)) else (if i < 7 then (s3_13 i) else (⟨0x9570091f7091d8091b70979709ffe0960c08dba,0x630805a0106084057ff053290582d0000005544⟩)))
def ch3_5_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1400002) else (0x0)) else (if i < 3 then (0x1400002) else (0x0))) else (if i < 6 then (if i < 5 then (0x0) else (0x1400002)) else (if i < 7 then (0x0) else (0x1400002)))
theorem t3_13_5a0 : LiftSpan m3_10 m3_30 s3_13 s3_13_5 8 0 8 := verifyLift ch3_5_1 (by decide +kernel)
def s3_31_5 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x554400000056e605e3f00000060090000006226,0x8dba08dba0934609346088d8088d80967f08cd7⟩) else (s3_31 i)) else (s3_31 i)) else (if i < 6 then (if i < 5 then (s3_31 i) else (⟨0x6084056b6061cd066dc05e3f06b4a0645a06d0d,0x91d80000008cd700000082480874b08b3f083dc⟩)) else (s3_31 i))
def ch3_5_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x700a00800004) else (0x0)) else (0x0)) else (if i < 6 then (if i < 5 then (0x0) else (0x700a00800004)) else (0x0))
theorem t3_31_5a0 : LiftSpan m3_30 m3_10 s3_31 s3_31_5 8 0 8 := verifyLift ch3_5_3 (by decide +kernel)
def ch3_6_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1) else (0x0)) else (if i < 3 then (0x0) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x600a00c00004)) else (if i < 7 then (0x1400002) else (0x0)))
theorem t3_13_6a0 : LiftSpan m3_12 s3_32 s3_13_5 m3_13 8 0 8 := verifyLift ch3_6_1 (by decide +kernel)
def ch3_6_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x0)) else (if i < 3 then (0x0) else (0x2801))) else (if i < 6 then (if i < 5 then (0x0) else (0xc01401803)) else (if i < 7 then (0x2801) else (0x0)))
theorem t3_31_6a0 : LiftSpan s3_32 m3_12 s3_31_5 m3_31 8 0 8 := verifyLift ch3_6_3 (by decide +kernel)
def s3_23_7 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x7cff080f407fff08b3f0859f0878d08b3f08b3f,0x732a0000000000000000000000000⟩) else (⟨0x7b8407ce008b3f0967f07f28087780967f0967f,0x6a730000000000000000000000000⟩)) else (s3_23 i)) else (s3_23 i)
def ch3_7_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (0x2801) else (0x0)) else (0x0)
theorem t3_23_7a0 : LiftSpan m3_20 m3_30 s3_23 s3_23_7 8 0 8 := verifyLift ch3_7_2 (by decide +kernel)
def s3_32_7 (i : ℕ) : Row := if i < 4 then (s3_32 i) else (if i < 6 then (if i < 5 then (s3_32 i) else (⟨0x6a730732a,0x878d0859e08b3f08b3f080f007cf608b3f07fff⟩)) else (s3_32 i))
def ch3_7_3 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0x400002)) else (0x0))
theorem t3_32_7a0 : LiftSpan m3_30 m3_20 s3_32 s3_32_7 8 0 8 := verifyLift ch3_7_3 (by decide +kernel)
def ch3_8_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x2001) else (0x0)) else (0x0)) else (0x0)
theorem t3_23_8a0 : LiftSpan m3_21 m3_31 s3_23_7 m3_23 8 0 8 := verifyLift ch3_8_2 (by decide +kernel)
def ch3_8_3 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x1) else (0x0)) else (0x0))
theorem t3_32_8a0 : LiftSpan m3_31 m3_21 s3_32_7 m3_32 8 0 8 := verifyLift ch3_8_3 (by decide +kernel)
theorem stage3 {q t u v : Square} (h : FourCycleAll q t u v 1 2 2 2) (keys : ArgSpan args 0 argCount) (old : Present q t u v board2) : Present q t u v board3 := by
  obtain ⟨i,j,k,l,st⟩ := old
  have kn0 := known_of (P:=v3_0) keys (by decide +kernel)
  obtain ⟨i0,h0,pr0⟩ := advance_sound kn0 a3_0 st.a st.b.index st.c.index st.d.index st.ab st.ac st.ad
  have kn1 := known_of (P:=v3_1) keys (by decide +kernel)
  obtain ⟨i1,h1,pr1⟩ := advance_sound kn1 a3_1 st.b st.a.index st.c.index st.d.index st.ba st.bc st.bd
  have kn2 := known_of (P:=v3_2) keys (by decide +kernel)
  obtain ⟨i2,h2,pr2⟩ := advance_sound kn2 a3_2 st.c st.a.index st.b.index st.d.index st.ca st.cb st.cd
  have kn3 := known_of (P:=v3_3) keys (by decide +kernel)
  obtain ⟨i3,h3,pr3⟩ := advance_sound kn3 a3_3 st.d st.a.index st.b.index st.c.index st.da st.db st.dc
  have g01 : Both q t 1 := ⟨by decide,by decide,h.plus.adjacent.1,h.tq⟩
  have g02 : Both q u 3 := ⟨by decide,by decide,h.plus.qu,h.plus.uq⟩
  have g03 : Both q v 5 := ⟨by decide,by decide,h.qv,h.plus.adjacent.2.2.2⟩
  have g12 : Both t u 2 := ⟨by decide,by decide,h.plus.adjacent.2.1,h.ut⟩
  have g13 : Both t v 4 := ⟨by decide,by decide,h.plus.tv,h.plus.vt⟩
  have g23 : Both u v 2 := ⟨by decide,by decide,h.plus.adjacent.2.2.1,h.vu⟩
  obtain ⟨r01,r10⟩ := usePairs d3_01a0 g01 h0 h1 pr0 pr1 st.ab
  obtain ⟨r02,r20⟩ := usePairs d3_02a0 g02 h0 h2 pr0 pr2 st.ac
  obtain ⟨r03,r30⟩ := usePairs d3_03a0 g03 h0 h3 pr0 pr3 st.ad
  obtain ⟨r12,r21⟩ := usePairs d3_12a0 g12 h1 h2 pr1 pr2 st.bc
  obtain ⟨r13,r31⟩ := usePairs d3_13a0 g13 h1 h3 pr1 pr3 st.bd
  obtain ⟨r23,r32⟩ := usePairs d3_23a0 g23 h2 h3 pr2 pr3 st.cd
  have r02_0 := useLift t3_02_0a0 h0.index h1.index r01 r21 r02
  have r20_0 := useLift t3_20_0a0 h2.index h1.index r21 r01 r20
  have r02_1 := useLift t3_02_1a0 h0.index h3.index r03 r23 r02_0
  have r20_1 := useLift t3_20_1a0 h2.index h3.index r23 r03 r20_0
  have r03_2 := useLift t3_03_2a0 h0.index h1.index r01 r31 r03
  have r30_2 := useLift t3_30_2a0 h3.index h1.index r31 r01 r30
  have r03_3 := useLift t3_03_3a0 h0.index h2.index r02_1 r32 r03_2
  have r30_3 := useLift t3_30_3a0 h3.index h2.index r32 r02_1 r30_2
  have r12_4 := useLift t3_12_4a0 h1.index h0.index r10 r20_1 r12
  have r21_4 := useLift t3_21_4a0 h2.index h0.index r20_1 r10 r21
  have r13_5 := useLift t3_13_5a0 h1.index h0.index r10 r30_3 r13
  have r31_5 := useLift t3_31_5a0 h3.index h0.index r30_3 r10 r31
  have r13_6 := useLift t3_13_6a0 h1.index h2.index r12_4 r32 r13_5
  have r31_6 := useLift t3_31_6a0 h3.index h2.index r32 r12_4 r31_5
  have r23_7 := useLift t3_23_7a0 h2.index h0.index r20_1 r30_3 r23
  have r32_7 := useLift t3_32_7a0 h3.index h0.index r30_3 r20_1 r32
  have r23_8 := useLift t3_23_8a0 h2.index h1.index r21_4 r31_6 r23_7
  have r32_8 := useLift t3_32_8a0 h3.index h1.index r31_6 r21_4 r32_7
  exact ⟨i0,i1,i2,i3,h0,h1,h2,h3,r01,r02_1,r03_3,r10,r12_4,r13_6,r20_1,r21_4,r23_8,r30_3,r31_6,r32_8⟩
end

end ElevenPilot.Path.C1222
