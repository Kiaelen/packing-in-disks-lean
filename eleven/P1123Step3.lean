module
public import PackedRows
public import P1123State2
public import P1123State3
public import X1123Tiles

@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Path.C1123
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
def s3_01 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,106,143,[0x108008865888c7873382538c8d90f88cd592740008002380098197864d859f7fff8b3f8c897fff90df00000009000a0010800887998c348b3f967f90df927400060011800300138008825a7c148b3f967f7fff8d97000600368003000700080002003380087dcd81e880f47fff864d88c77cf08c3400007d15000a002180077bc37dcc7c49773381ae86598004879600000005000a000480036f210001000c800474327f928b3f90e07fff7e98967f967f00080001800800007c5980f47fff8b3f859f87348b3f8b3f0000000300040006000d])
def s3_02 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,129,143,[0x6501685264e95ff562da5f495f5700080011800480030001001180046a83621c614c62045bb15ff55c645c720008003680048a6980030002006a8003000969e5615c64cf614c5c725f575e3f5bd4000900118004907000010011800469d76170697f68ba5c645f49697f5e3f000000008a2b967f80038003959095900000000700086f8f66e06a5366e0621c65016170617c001b0011800977f66f8f72916f776a836d6869d769e5000800018006001d800300056f7766e06a0968a9620464e9697f614e000900128003967f00000000967f967f000072ba6a526dca69f262036849697f64cf0000000000008b3f85300000800380030000000300040006001a,0x6d68])
def s3_03 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x6880063df0697f0697f05f3405deb0697f05e3f⟩) else (⟨0x0,0x651705e200697f0697f05e3e05a5e0697f05e3f⟩)) else (if i < 3 then (⟨0x0,0x6d960652f0687d06517060230630805f7705f85⟩) else (⟨0x0,0x652f05e2c063df05e3f0594805aa1059990589f⟩))) else (if i < 6 then (if i < 5 then (⟨0x0,0x5f77059900697f0697f0527f054e90697f05e3f⟩) else (⟨0x0,0x5f850589d05e3f05e3f053eb054f705e3f052ff⟩)) else (if i < 7 then (⟨0x0,0x60230594d05f3405e3f054e205595052ff053f4⟩) else (⟨0x0,0x630805aa105def05a80055950587a054e9054f7⟩)))
def s3_10 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x9274090df0967f0967f08c34087960967f08b3f⟩) else (⟨0x0,0x8cd507fff0967f0967f07cf0080040967f08b3f⟩)) else (if i < 3 then (⟨0x0,0x90f808c890927408d97088c70865907e9808734⟩) else (⟨0x0,0x8c8d08b3f090df07fff0864d081ae07fff0859f⟩))) else (if i < 6 then (if i < 5 then (⟨0x6f2100000,0x825307fff0967f0967f07fff07733090e008b3f⟩) else (⟨0x0,0x87330859f08b3f08b3f080f407c4908b3f07fff⟩)) else (if i < 7 then (⟨0x0,0x88c70864d08c3407c14081e807dcc07f92080f4⟩) else (⟨0x7d150000000000,0x865808197087990825a07dcd07bc30743207c59⟩)))
def s3_12 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,106,143,[0x108008866188c7873482c48c8d90f88da3927400080023800981b4864d859f7fff8b3f8c8d7db090df00000009000a0010800887998c348b3f967f90df9274000600118003001380087f9d79a18b3f967f7db08da4000600368003000700080002003380087dcd81e880f47fec864d88c77d458c3400007d5e000a002180077bc97dcd7c59780781ba865f8309879900000005000a000480036f210001000c800477377fff8b3f90e07fff827b967f967f00080001800800007c5980f47fff8b3f859f87348b3f8b3f0000000300040006000d])
def s3_13 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,125,143,[0x68705fe2630d5e4c5a0b5de25a405a5a90088c56000a000680039a96916d8b3f000000000005001280045772000100368005006780048b3f00000009646900040007800353f359db5e3f56c300040011800800098003654a5e4300020036800500038003000000000002003680030007000869820003002380045e5753f353f300000004001180048aec887183ef000072fe6a976de869276533687064d764d78569000d0022800383ef900486af83ef000000050006001180065e4353f3000200128003967f83ef83ef967f967f00000006000180035f0253f353f3697f53f30000000000008b3f83ef83ef8619861900000003000400060011])
def s3_20 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,128,143,[0x1080086d686a8369e569d76f8f77f66f7772ba000800018005004780046501621c615c617066e06f8f66e06a5200000009000000008a2b8a2b000000008b3f00006852614c64cf697f6a5372916a096dca0000001b00048003967f0001003680038b3f64e96204614c68ba66e06f7768a969f200000007000880038a699070000f0011800485305ff55bb15c725c64621c6a83620462030000000a000180038003000100018003000062da5ff55f575f4965016d6864e9684900000005000b001180085f495c645e3f697f617069d7697f697f0000800380039590959000000000967f80035f575c725bd45e3f617c69e5614e64cf0000000300040006001d])
def s3_21 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x9274090df0967f0967f08c34087990967f08b3f⟩) else (⟨0x0,0x8da307db00967f0967f07d45083090967f08b3f⟩)) else (if i < 3 then (⟨0x0,0x90f808c8d0927408da4088c70865f0827b08734⟩) else (⟨0x0,0x8c8d08b3f090df07db00864d081ba07fff0859f⟩))) else (if i < 6 then (if i < 5 then (⟨0x6f2100000,0x82c407fff0967f0967f07fec07807090e008b3f⟩) else (⟨0x0,0x87340859f08b3f08b3f080f407c5908b3f07fff⟩)) else (if i < 7 then (⟨0x0,0x88c70864d08c34079a1081e807dcd07fff080f4⟩) else (⟨0x7d5e0000000000,0x8661081b40879907f9d07dcd07bc90773707c59⟩)))
def s3_23 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x7cfc080f407fff08b3f0859e0876908b3f08b3f,0x0⟩) else (⟨0x7c8007f7308b3f0967f07fbc087650967f0967f,0x6a610000000000000000000000000⟩)) else (if i < 3 then (⟨0x808207dcd07ce407c0f0829c08b100831008799,0x0⟩) else (⟨0x7dcd081e5080f407fef0864d088c707c0208c34,0x0⟩))) else (if i < 6 then (if i < 5 then (⟨0x824007ce008b3f0967f08b3f08d8f0967f0967f,0x0⟩) else (⟨0x879308c3408b3f0967f090df092740967f0967f,0x0⟩)) else (if i < 7 then (⟨0x82900864c0859f07ce008b3f08d3708b3f090df,0x0⟩) else (⟨0x8b10088c30878d0874f08d35095a508dab09274,0x0⟩)))
def s3_30 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x54f7053f4052ff05e3f0589f05f8505e3f05e3f,0x0⟩) else (⟨0x54e9052ff05e3f0697f0599905f770697f0697f,0x0⟩)) else (if i < 3 then (⟨0x587a05595054f7054e905aa10630805a5e05deb,0x0⟩) else (⟨0x5595054e2053eb0527f059480602305e3e05f34,0x0⟩))) else (if i < 6 then (if i < 5 then (⟨0x5a8005e3f05e3f0697f05e3f065170697f0697f,0x0⟩) else (⟨0x5def05f3405e3f0697f063df0687d0697f0697f,0x0⟩)) else (if i < 7 then (⟨0x5aa10594d0589d0599005e2c0652f05e20063df,0x0⟩) else (⟨0x63080602305f8505f770652f06d960651706880,0x0⟩)))
def s3_31 (i : ℕ) : Row := packedRows%(i,⟨0,0⟩,8,137,143,[0x64690000698272fe0009001180038c5600000002001080065fe20001000980035f026a970002001280030009000000000003002280048b3f0000630d00000000654a5f026de800080011800300048003967f00000000967f8b3f5e4c000000005e435f0269275f025f0200000007000800000011001180030001800383ef5a0b00020001800353f365330002001180039a960000000000008aec900483ef83ef5de2577259db53f35e576870000e002380030005916d000200118003887186af967f86195a4053f35e3f5e4353f364d75e43697f00008b3f8b3f967f967f83ef83ef967f86195a5a53f356c353f353f364d753f353f300000003000400060021,0x900800010011800485690000000068700000])
def s3_32 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x0,0x9274090df0967f0967f08c34087990967f08b3f⟩) else (⟨0x0,0x8dab08b3f0967f0967f07c02083100967f08b3f⟩)) else (if i < 3 then (⟨0x0,0x95a508d370927408d8f088c708b100876508769⟩) else (⟨0x0,0x8d3508b3f090df08b3f0864d0829c07fbc0859e⟩))) else (if i < 6 then (if i < 5 then (⟨0x0,0x874f07ce00967f0967f07fef07c0f0967f08b3f⟩) else (⟨0x6a6100000,0x878d0859f08b3f08b3f080f407ce408b3f07fff⟩)) else (if i < 7 then (⟨0x0,0x88c30864c08c3407ce0081e507dcd07f73080f4⟩) else (⟨0x0,0x8b1008290087930824007dcd0808207c8007cfc⟩)))
theorem d3_01a0 : PairSpan v3_0 v3_1 m2_01 s3_01 s3_10 1 0 8 := verifyPairs (by decide +kernel)
theorem d3_02a0 : PairSpan v3_0 v3_2 m2_02 s3_02 s3_20 2 0 8 := verifyPairs (by decide +kernel)
theorem d3_03a0 : PairSpan v3_0 v3_3 m2_03 s3_03 s3_30 4 0 8 := verifyPairs (by decide +kernel)
theorem d3_12a0 : PairSpan v3_1 v3_2 m2_12 s3_12 s3_21 1 0 8 := verifyPairs (by decide +kernel)
theorem d3_13a0 : PairSpan v3_1 v3_3 m2_13 s3_13 s3_31 3 0 8 := verifyPairs (by decide +kernel)
theorem d3_23a0 : PairSpan v3_2 v3_3 m2_23 s3_23 s3_32 2 0 8 := verifyPairs (by decide +kernel)
def s3_01_0 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (s3_01 i) else (⟨0x743207f9208b3f090e007fff07e980967f0967f,0x72e306f2100000000000000000000⟩)) else (s3_01 i)) else (if i < 6 then (if i < 5 then (⟨0x825a07c1408b3f0967f07fff08d970967f0967f,0x6d430000000000000000000000000⟩) else (⟨0x879908c3408b3f0967f090df092740967f0967f,0x6d510000000000000000000000000⟩)) else (s3_01 i))
def ch3_0_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x0) else (0x2801)) else (0x0)) else (if i < 6 then (0x2801) else (0x0))
theorem t3_01_0a0 : LiftSpan s3_02 s3_12 s3_01 s3_01_0 8 0 8 := verifyLift ch3_0_0 (by decide +kernel)
def s3_10_0 (i : ℕ) : Row := if i < 4 then (s3_10 i) else (if i < 6 then (if i < 5 then (s3_10 i) else (⟨0x6d5106d430000000000072e300000,0x87330859f08b3f08b3f080f407c4908b3f07fff⟩)) else (s3_10 i))
def ch3_0_1 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0xa01000803)) else (0x0))
theorem t3_10_0a0 : LiftSpan s3_12 s3_02 s3_10 s3_10_0 8 0 8 := verifyLift ch3_0_1 (by decide +kernel)
def s3_02_1 (i : ℕ) : Row := packedRows%(i,s3_02 i,8,96,95,[0x6d686501685264e95ff562da5f495f57000000008bd90000800380038003974800006a83621c614c62045bb15ff55c645c720000000088b900008a698003800393f90000000969e5615c64cf614c5c725f575e3f5bd48db690208ebe967f93f6989195909a0d00000001000700086f8f66e06a5366e0621c65016170617c0000000084d900420001800300009018000000010005000172ba6a526dca69f262036849697f64cf000084e0838d8b3f88b3000080038ebe0000000300040006001a])
def ch3_1_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x0)) else (if i < 3 then (0x0) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x1c0300500600800006)) else (0x1400002))
theorem t3_02_1a0 : LiftSpan s3_01_0 s3_21 s3_02 s3_02_1 8 0 8 := verifyLift ch3_1_0 (by decide +kernel)
def s3_20_1 (i : ℕ) : Row := packedRows%(i,s3_20 i,8,109,111,[0x8db600000004001080046d686a8369e569d76f8f77f66f7772ba000800048003902000010038800484e06501621c615c617066e06f8f66e06a52000000098bd988b98ebe8a2b84d900008b3f838d6852614c64cf697f6a5372916a096dca000000010007000880038a6993f600220011800488b35ff55bb15c725c64621c6a836204620300008003800398918003000e00018003000062da5ff55f575f4965016d6864e96849000000050001974893f99a0d959090180000967f8ebe5f575c725bd45e3f617c69e5614e64cf00000003000400060020])
def ch3_1_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x380600a00c00005) else (0x0)) else (if i < 3 then (0x2801) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x380600a00c00005)) else (if i < 7 then (0x1400002) else (0x2801)))
theorem t3_20_1a0 : LiftSpan s3_21 s3_01_0 s3_20 s3_20_1 8 0 8 := verifyLift ch3_1_2 (by decide +kernel)
def ch3_2_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1401802) else (0x0)) else (0x0)) else (if i < 6 then (0x0) else (if i < 7 then (0x2801) else (0x0)))
theorem t3_02_2a0 : LiftSpan s3_03 s3_23 s3_02_1 m3_02 8 0 8 := verifyLift ch3_2_0 (by decide +kernel)
def ch3_2_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (0x0) else (if i < 3 then (0x0) else (0x1))) else (if i < 6 then (if i < 5 then (0x0) else (0x1800002)) else (0x0))
theorem t3_20_2a0 : LiftSpan s3_23 s3_03 s3_20_1 m3_20 8 0 8 := verifyLift ch3_2_2 (by decide +kernel)
def s3_03_3 (i : ℕ) : Row := if i < 4 then (s3_03 i) else (if i < 6 then (if i < 5 then (s3_03 i) else (⟨0x977300000,0x5f850589d05e3f05e3f053eb054f705e3f052ff⟩)) else (s3_03 i))
def ch3_3_0 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0x801)) else (0x0))
theorem t3_03_3a0 : LiftSpan s3_01_0 s3_31 s3_03 s3_03_3 8 0 8 := verifyLift ch3_3_0 (by decide +kernel)
def s3_30_3 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (s3_30 i) else (⟨0x54e9052ff05e3f0697f0599905f770697f0697f,0x97730000000000000000000000000⟩)) else (s3_30 i)) else (s3_30 i)
def ch3_3_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x0) else (0x2801)) else (0x0)) else (0x0)
theorem t3_30_3a0 : LiftSpan s3_31 s3_01_0 s3_30 s3_30_3 8 0 8 := verifyLift ch3_3_3 (by decide +kernel)
def ch3_4_0 (i : ℕ) : ℕ := if i < 4 then (0x0) else (if i < 6 then (if i < 5 then (0x0) else (0x1)) else (0x0))
theorem t3_03_4a0 : LiftSpan m3_02 s3_32 s3_03_3 m3_03 8 0 8 := verifyLift ch3_4_0 (by decide +kernel)
def ch3_4_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x2801) else (0x0)) else (0x0)) else (0x0)
theorem t3_30_4a0 : LiftSpan s3_32 m3_02 s3_30_3 m3_30 8 0 8 := verifyLift ch3_4_3 (by decide +kernel)
def ch3_5_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x500800400004) else (0x0)) else (0x0)) else (if i < 6 then (if i < 5 then (0x0) else (0x2801)) else (0x0))
theorem t3_12_5a0 : LiftSpan s3_10_0 m3_20 s3_12 m3_12 8 0 8 := verifyLift ch3_5_1 (by decide +kernel)
def ch3_5_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (0x1) else (0x0)) else (if i < 6 then (if i < 5 then (0x1) else (0x1400002)) else (0x0))
theorem t3_21_5a0 : LiftSpan m3_20 s3_10_0 s3_21 m3_21 8 0 8 := verifyLift ch3_5_2 (by decide +kernel)
def s3_13_6 (i : ℕ) : Row := if i < 4 then (if i < 2 then (if i < 1 then (⟨0x8b3f083ef083ef0861908619,0x6fa905f020701306a73053f30651b0697f064d3⟩) else (s3_13 i)) else (if i < 3 then (s3_13 i) else (⟨0x83ef08aec08871083ef,0x698205f020694d0648c053f305e5705df705e3e⟩))) else (if i < 6 then (if i < 5 then (s3_13 i) else (⟨0x967f00000000000967f0967f,0x6469000000638905ebb053f3059db05e3f05993⟩)) else (if i < 7 then (⟨0x8b3f08b3f,0x64a205fe1053f3057720594c05a36⟩) else (s3_13 i)))
def ch3_6_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x380500800800005) else (0x0)) else (if i < 3 then (0x0) else (0x500800400004))) else (if i < 6 then (if i < 5 then (0x0) else (0xa01000003)) else (if i < 7 then (0x500800400004) else (0x0)))
theorem t3_13_6a0 : LiftSpan s3_10_0 m3_30 s3_13 s3_13_6 8 0 8 := verifyLift ch3_6_1 (by decide +kernel)
def s3_31_6 (i : ℕ) : Row := packedRows%(i,s3_31 i,8,110,111,[0x90080001001280048569000000006870000064690000698272fe5f026fa9000000010009000e00018003000d80038b3f0000630d64a26389654a694d6de85f0270130000000b00048003967f00000000967f8b3f5e4c5fe15ebb5e43648c69275f026a7300000007000800019a960000000000008aec900483ef83ef5de2577259db53f35e57687053f3651b00000005916d002400118003887186af967f86195a40594c5e3f5e435df764d75e43697f00008b3f8b3f967f967f83ef83ef967f86195a5a5a36599353f35e3e64d753f364d300000003000400060021])
def ch3_6_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x600a00c00004) else (0x1801802)) else (if i < 3 then (0x1) else (0x0))) else (if i < 6 then (0x600a00c00004) else (if i < 7 then (0x0) else (0x1)))
theorem t3_31_6a0 : LiftSpan m3_30 s3_10_0 s3_31 s3_31_6 8 0 8 := verifyLift ch3_6_3 (by decide +kernel)
def ch3_7_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0xc01400003) else (0x0)) else (if i < 3 then (0x0) else (0x1400002))) else (if i < 6 then (if i < 5 then (0x0) else (0x700c00800004)) else (0x2801))
theorem t3_13_7a0 : LiftSpan m3_12 s3_32 s3_13_6 m3_13 8 0 8 := verifyLift ch3_7_1 (by decide +kernel)
def ch3_7_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0xa00c00003) else (0x0)) else (if i < 3 then (0x2801) else (0x0))) else (if i < 6 then (if i < 5 then (0x0) else (0x700c00c00004)) else (if i < 7 then (0x1400002) else (0x2801)))
theorem t3_31_7a0 : LiftSpan s3_32 m3_12 s3_31_6 m3_31 8 0 8 := verifyLift ch3_7_3 (by decide +kernel)
def ch3_8_2 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x500800400004) else (0x0)) else (0x0)) else (if i < 6 then (if i < 5 then (0x0) else (0x2801)) else (0x0))
theorem t3_23_8a0 : LiftSpan m3_21 m3_31 s3_23 m3_23 8 0 8 := verifyLift ch3_8_2 (by decide +kernel)
def ch3_8_3 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (0x1) else (0x0)) else (if i < 6 then (if i < 5 then (0x1) else (0x1400002)) else (0x0))
theorem t3_32_8a0 : LiftSpan m3_31 m3_21 s3_32 m3_32 8 0 8 := verifyLift ch3_8_3 (by decide +kernel)
def ch3_9_0 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1400002) else (0x0)) else (0x0)) else (0x0)
theorem t3_01_9a0 : LiftSpan m3_02 m3_12 s3_01_0 m3_01 8 0 8 := verifyLift ch3_9_0 (by decide +kernel)
def ch3_9_1 (i : ℕ) : ℕ := if i < 4 then (if i < 2 then (if i < 1 then (0x1) else (0x0)) else (0x0)) else (if i < 6 then (if i < 5 then (0x0) else (0x1)) else (0x0))
theorem t3_10_9a0 : LiftSpan m3_12 m3_02 s3_10_0 m3_10 8 0 8 := verifyLift ch3_9_1 (by decide +kernel)
theorem stage3 {q t u v : Square} (h : FourCycleAll q t u v 1 1 2 3) (keys : ArgSpan args 0 argCount) (old : Present q t u v board2) : Present q t u v board3 := by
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
  have g02 : Both q u 2 := ⟨by decide,by decide,h.plus.qu,h.plus.uq⟩
  have g03 : Both q v 4 := ⟨by decide,by decide,h.qv,h.plus.adjacent.2.2.2⟩
  have g12 : Both t u 1 := ⟨by decide,by decide,h.plus.adjacent.2.1,h.ut⟩
  have g13 : Both t v 3 := ⟨by decide,by decide,h.plus.tv,h.plus.vt⟩
  have g23 : Both u v 2 := ⟨by decide,by decide,h.plus.adjacent.2.2.1,h.vu⟩
  obtain ⟨r01,r10⟩ := usePairs d3_01a0 g01 h0 h1 pr0 pr1 st.ab
  obtain ⟨r02,r20⟩ := usePairs d3_02a0 g02 h0 h2 pr0 pr2 st.ac
  obtain ⟨r03,r30⟩ := usePairs d3_03a0 g03 h0 h3 pr0 pr3 st.ad
  obtain ⟨r12,r21⟩ := usePairs d3_12a0 g12 h1 h2 pr1 pr2 st.bc
  obtain ⟨r13,r31⟩ := usePairs d3_13a0 g13 h1 h3 pr1 pr3 st.bd
  obtain ⟨r23,r32⟩ := usePairs d3_23a0 g23 h2 h3 pr2 pr3 st.cd
  have r01_0 := useLift t3_01_0a0 h0.index h2.index r02 r12 r01
  have r10_0 := useLift t3_10_0a0 h1.index h2.index r12 r02 r10
  have r02_1 := useLift t3_02_1a0 h0.index h1.index r01_0 r21 r02
  have r20_1 := useLift t3_20_1a0 h2.index h1.index r21 r01_0 r20
  have r02_2 := useLift t3_02_2a0 h0.index h3.index r03 r23 r02_1
  have r20_2 := useLift t3_20_2a0 h2.index h3.index r23 r03 r20_1
  have r03_3 := useLift t3_03_3a0 h0.index h1.index r01_0 r31 r03
  have r30_3 := useLift t3_30_3a0 h3.index h1.index r31 r01_0 r30
  have r03_4 := useLift t3_03_4a0 h0.index h2.index r02_2 r32 r03_3
  have r30_4 := useLift t3_30_4a0 h3.index h2.index r32 r02_2 r30_3
  have r12_5 := useLift t3_12_5a0 h1.index h0.index r10_0 r20_2 r12
  have r21_5 := useLift t3_21_5a0 h2.index h0.index r20_2 r10_0 r21
  have r13_6 := useLift t3_13_6a0 h1.index h0.index r10_0 r30_4 r13
  have r31_6 := useLift t3_31_6a0 h3.index h0.index r30_4 r10_0 r31
  have r13_7 := useLift t3_13_7a0 h1.index h2.index r12_5 r32 r13_6
  have r31_7 := useLift t3_31_7a0 h3.index h2.index r32 r12_5 r31_6
  have r23_8 := useLift t3_23_8a0 h2.index h1.index r21_5 r31_7 r23
  have r32_8 := useLift t3_32_8a0 h3.index h1.index r31_7 r21_5 r32
  have r01_9 := useLift t3_01_9a0 h0.index h2.index r02_2 r12_5 r01_0
  have r10_9 := useLift t3_10_9a0 h1.index h2.index r12_5 r02_2 r10_0
  exact ⟨i0,i1,i2,i3,h0,h1,h2,h3,r01_9,r02_2,r03_4,r10_9,r12_5,r13_7,r20_2,r21_5,r23_8,r30_4,r31_7,r32_8⟩
end

end ElevenPilot.Path.C1123
