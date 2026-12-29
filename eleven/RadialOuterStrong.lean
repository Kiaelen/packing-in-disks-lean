module

public import RadialRules

@[expose] public section
namespace ElevenPilot.OuterStrong

def subT0 : KDTree := (.splitY .drop (.splitY .drop .drop))
theorem subP0 : checkTree kOuterStrong ⟨0,209715200000,0,419430400000⟩ subT0 = true := by decide +kernel
def subT1 : KDTree := (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,47497,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩])) (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,59311,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩])))) (.splitY (.splitX .drop (.splitY (.arc [⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩]))) (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨1,0,77487,0,0,0,0,0,0⟩])))) (.arc [⟨0,0,79146,0,0,0,0,0,0⟩,⟨1,0,71151,0,0,0,0,0,0⟩])))))
theorem subP1 : checkTree kOuterStrong ⟨209715200000,419430400000,0,209715200000⟩ subT1 = true := by decide +kernel
def subT2 : KDTree := .drop
theorem subP2 : checkTree kOuterStrong ⟨209715200000,314572800000,209715200000,262144000000⟩ subT2 = true := by decide +kernel
def subT3 : KDTree := .drop
theorem subP3 : checkTree kOuterStrong ⟨209715200000,262144000000,262144000000,314572800000⟩ subT3 = true := by decide +kernel
def subT4 : KDTree := (.splitY .drop (.splitY .drop .drop))
theorem subP4 : checkTree kOuterStrong ⟨262144000000,288358400000,262144000000,314572800000⟩ subT4 = true := by decide +kernel
def subT5 : KDTree := .drop
theorem subP5 : checkTree kOuterStrong ⟨288358400000,301465600000,262144000000,288358400000⟩ subT5 = true := by decide +kernel
def subT6 : KDTree := .drop
theorem subP6 : checkTree kOuterStrong ⟨301465600000,314572800000,262144000000,275251200000⟩ subT6 = true := by decide +kernel
def subT7 : KDTree := (.splitX .drop (.splitY (.splitX .drop (.splitX .drop (.splitY .drop (.splitY (.splitX .drop (.arc [⟨0,13219,123218,0,0,0,0,0,0⟩,⟨1,37262,104672,0,0,0,0,0,0⟩])) (.splitX (.splitX .drop (.arc [⟨0,13379,123699,0,0,0,0,0,0⟩,⟨1,37462,104964,0,0,0,0,0,0⟩])) (.arc [⟨0,13379,123699,0,0,0,0,0,0⟩,⟨1,37262,104964,0,0,0,0,0,0⟩])))))) (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitY (.splitX .drop (.arc [⟨0,13940,125695,0,0,0,0,0,0⟩,⟨1,38639,106147,0,0,0,0,0,0⟩])) (.arc [⟨0,14020,125954,0,0,0,0,0,0⟩,⟨1,38832,106297,0,0,0,0,0,0⟩])))))) (.splitY (.splitX (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,13539,124187,0,0,0,0,0,0⟩,⟨1,37858,105257,0,0,0,0,0,0⟩])) (.arc [⟨0,13699,124682,0,0,0,0,0,0⟩,⟨1,38055,105552,0,0,0,0,0,0⟩]))) (.arc [⟨0,13699,124187,0,0,0,0,0,0⟩,⟨1,37660,105257,0,0,0,0,0,0⟩])) (.arc [⟨0,14020,125185,0,0,0,0,0,0⟩,⟨1,38445,105849,0,0,0,0,0,0⟩])))))
theorem subP7 : checkTree kOuterStrong ⟨301465600000,314572800000,275251200000,281804800000⟩ subT7 = true := by decide +kernel
def subT8 : KDTree := (.splitX .drop (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.arc [⟨0,14662,128099,0,0,0,0,0,0⟩,⟨1,40158,107509,0,0,0,0,0,0⟩]))))))))
theorem subP8 : checkTree kOuterStrong ⟨301465600000,308019200000,281804800000,285081600000⟩ subT8 = true := by decide +kernel
def subT9 : KDTree := (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,15304,130412,0,0,0,0,0,0⟩,⟨1,41534,108749,0,0,0,0,0,0⟩])))))))) (.splitY (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.arc [⟨0,14983,129232,0,0,0,0,0,0⟩,⟨1,40897,108125,0,0,0,0,0,0⟩]))))) (.splitY (.splitX (.splitX .drop (.splitY .drop (.arc [⟨0,14822,128660,0,0,0,0,0,0⟩,⟨1,40529,107816,0,0,0,0,0,0⟩]))) (.arc [⟨0,14822,128378,0,0,0,0,0,0⟩,⟨1,40344,107662,0,0,0,0,0,0⟩])) (.arc [⟨0,14983,128945,0,0,0,0,0,0⟩,⟨1,40714,107971,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,15143,129816,0,0,0,0,0,0⟩,⟨1,41171,108436,0,0,0,0,0,0⟩])))) (.arc [⟨0,15143,129522,0,0,0,0,0,0⟩,⟨1,41080,108281,0,0,0,0,0,0⟩])) (.splitX (.splitY (.splitX (.splitX .drop (.arc [⟨0,15224,130112,0,0,0,0,0,0⟩,⟨1,41353,108592,0,0,0,0,0,0⟩])) (.arc [⟨0,15224,130112,0,0,0,0,0,0⟩,⟨1,41262,108592,0,0,0,0,0,0⟩])) (.arc [⟨0,15304,130412,0,0,0,0,0,0⟩,⟨1,41444,108749,0,0,0,0,0,0⟩])) (.arc [⟨0,15304,130112,0,0,0,0,0,0⟩,⟨1,41080,108592,0,0,0,0,0,0⟩]))) (.arc [⟨0,15304,129522,0,0,0,0,0,0⟩,⟨1,40714,108281,0,0,0,0,0,0⟩]))))
theorem subP9 : checkTree kOuterStrong ⟨301465600000,308019200000,285081600000,288358400000⟩ subT9 = true := by decide +kernel
def nodeT10 : KDTree := .splitY subT8 subT9
theorem nodeP10 : checkTree kOuterStrong ⟨301465600000,308019200000,281804800000,288358400000⟩ nodeT10 = true := splitY_compose subP8 subP9
def subT11 : KDTree := (.splitY (.splitX (.splitY (.splitX (.splitX .drop (.splitY .drop (.splitY (.splitX .drop (.arc [⟨0,14261,126741,0,0,0,0,0,0⟩,⟨1,39406,106748,0,0,0,0,0,0⟩])) (.arc [⟨0,14341,127008,0,0,0,0,0,0⟩,⟨1,39595,106899,0,0,0,0,0,0⟩])))) (.splitY (.splitX (.splitY (.splitX .drop (.arc [⟨0,14100,126214,0,0,0,0,0,0⟩,⟨1,39024,106447,0,0,0,0,0,0⟩])) (.arc [⟨0,14180,126476,0,0,0,0,0,0⟩,⟨1,39215,106597,0,0,0,0,0,0⟩])) (.arc [⟨0,14180,126214,0,0,0,0,0,0⟩,⟨1,38832,106447,0,0,0,0,0,0⟩])) (.arc [⟨0,14341,126741,0,0,0,0,0,0⟩,⟨1,39215,106748,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX (.splitY (.splitX .drop (.splitX .drop (.arc [⟨0,14421,127277,0,0,0,0,0,0⟩,⟨1,39689,107051,0,0,0,0,0,0⟩]))) (.splitX (.splitX .drop (.arc [⟨0,14501,127549,0,0,0,0,0,0⟩,⟨1,39877,107203,0,0,0,0,0,0⟩])) (.arc [⟨0,14501,127549,0,0,0,0,0,0⟩,⟨1,39783,107203,0,0,0,0,0,0⟩]))) (.arc [⟨0,14501,127277,0,0,0,0,0,0⟩,⟨1,39595,107051,0,0,0,0,0,0⟩])) (.arc [⟨0,14662,127823,0,0,0,0,0,0⟩,⟨1,39971,107356,0,0,0,0,0,0⟩])) (.arc [⟨0,14662,127277,0,0,0,0,0,0⟩,⟨1,39215,107051,0,0,0,0,0,0⟩]))) (.arc [⟨0,14662,126214,0,0,0,0,0,0⟩,⟨1,38445,106447,0,0,0,0,0,0⟩])) (.arc [⟨0,15304,128378,0,0,0,0,0,0⟩,⟨1,39971,107662,0,0,0,0,0,0⟩]))
theorem subP11 : checkTree kOuterStrong ⟨308019200000,314572800000,281804800000,288358400000⟩ subT11 = true := by decide +kernel
def nodeT12 : KDTree := .splitX nodeT10 subT11
theorem nodeP12 : checkTree kOuterStrong ⟨301465600000,314572800000,281804800000,288358400000⟩ nodeT12 = true := splitX_compose nodeP10 subP11
def nodeT13 : KDTree := .splitY subT7 nodeT12
theorem nodeP13 : checkTree kOuterStrong ⟨301465600000,314572800000,275251200000,288358400000⟩ nodeT13 = true := splitY_compose subP7 nodeP12
def nodeT14 : KDTree := .splitY subT6 nodeT13
theorem nodeP14 : checkTree kOuterStrong ⟨301465600000,314572800000,262144000000,288358400000⟩ nodeT14 = true := splitY_compose subP6 nodeP13
def nodeT15 : KDTree := .splitX subT5 nodeT14
theorem nodeP15 : checkTree kOuterStrong ⟨288358400000,314572800000,262144000000,288358400000⟩ nodeT15 = true := splitX_compose subP5 nodeP14
def subT16 : KDTree := (.splitY .drop (.splitY .drop .drop))
theorem subP16 : checkTree kOuterStrong ⟨288358400000,294912000000,288358400000,301465600000⟩ subT16 = true := by decide +kernel
def subT17 : KDTree := (.splitX .drop (.splitY (.splitX .drop (.splitY .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,15947,133106,0,0,0,0,0,0⟩,⟨1,42956,110099,0,0,0,0,0,0⟩]))))))))) (.splitX (.splitY .drop (.splitX (.splitY .drop (.splitX (.splitY .drop (.arc [⟨0,17629,135758,0,0,0,0,0,0⟩,⟨1,44250,111321,0,0,0,0,0,0⟩])) (.arc [⟨0,17170,135386,0,0,0,0,0,0⟩,⟨1,44080,111157,0,0,0,0,0,0⟩]))) (.splitY (.splitX (.splitY .drop (.arc [⟨0,16699,135020,0,0,0,0,0,0⟩,⟨1,43909,110993,0,0,0,0,0,0⟩])) (.arc [⟨0,16430,134660,0,0,0,0,0,0⟩,⟨1,43737,110829,0,0,0,0,0,0⟩])) (.arc [⟨0,16699,135386,0,0,0,0,0,0⟩,⟨1,43909,111157,0,0,0,0,0,0⟩])))) (.splitY (.splitY (.splitX .drop (.splitY (.splitX (.splitY .drop (.splitX .drop (.arc [⟨0,16027,133442,0,0,0,0,0,0⟩,⟨1,43131,110261,0,0,0,0,0,0⟩]))) (.arc [⟨0,16027,133274,0,0,0,0,0,0⟩,⟨1,43044,110180,0,0,0,0,0,0⟩])) (.arc [⟨0,16108,133613,0,0,0,0,0,0⟩,⟨1,43218,110341,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX .drop (.arc [⟨0,16188,133956,0,0,0,0,0,0⟩,⟨1,43392,110503,0,0,0,0,0,0⟩])) (.arc [⟨0,16269,134306,0,0,0,0,0,0⟩,⟨1,43565,110666,0,0,0,0,0,0⟩])) (.arc [⟨0,16269,133956,0,0,0,0,0,0⟩,⟨1,43218,110503,0,0,0,0,0,0⟩]))) (.arc [⟨0,16591,134660,0,0,0,0,0,0⟩,⟨1,43565,110829,0,0,0,0,0,0⟩])))))
theorem subP17 : checkTree kOuterStrong ⟨294912000000,301465600000,288358400000,294912000000⟩ subT17 = true := by decide +kernel
def subT18 : KDTree := (.splitX (.splitY (.splitX (.splitY .drop (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,19765,137723,0,0,0,0,0,0⟩,⟨1,45094,112153,0,0,0,0,0,0⟩])) .drop))) (.splitY (.splitX (.splitY .drop (.splitX (.splitY .drop (.arc [⟨0,19356,137314,0,0,0,0,0,0⟩,⟨1,44926,111986,0,0,0,0,0,0⟩])) (.arc [⟨0,18939,136914,0,0,0,0,0,0⟩,⟨1,44758,111819,0,0,0,0,0,0⟩]))) (.splitY (.splitX (.splitY .drop (.arc [⟨0,18513,136522,0,0,0,0,0,0⟩,⟨1,44590,111652,0,0,0,0,0,0⟩])) (.arc [⟨0,18076,136136,0,0,0,0,0,0⟩,⟨1,44420,111487,0,0,0,0,0,0⟩])) (.arc [⟨0,18513,136914,0,0,0,0,0,0⟩,⟨1,44590,111819,0,0,0,0,0,0⟩]))) (.arc [⟨0,19356,137723,0,0,0,0,0,0⟩,⟨1,44926,112153,0,0,0,0,0,0⟩]))) (.arc [⟨0,20943,139450,0,0,0,0,0,0⟩,⟨1,45593,112829,0,0,0,0,0,0⟩])) (.arc [⟨0,17880,136136,0,0,0,0,0,0⟩,⟨1,44250,111487,0,0,0,0,0,0⟩]))
theorem subP18 : checkTree kOuterStrong ⟨294912000000,301465600000,294912000000,301465600000⟩ subT18 = true := by decide +kernel
def nodeT19 : KDTree := .splitY subT17 subT18
theorem nodeP19 : checkTree kOuterStrong ⟨294912000000,301465600000,288358400000,301465600000⟩ nodeT19 = true := splitY_compose subP17 subP18
def nodeT20 : KDTree := .splitX subT16 nodeT19
theorem nodeP20 : checkTree kOuterStrong ⟨288358400000,301465600000,288358400000,301465600000⟩ nodeT20 = true := splitX_compose subP16 nodeP19
def subT21 : KDTree := (.splitX .drop (.arc [⟨0,20943,139199,0,0,0,0,0,0⟩,⟨1,45593,114211,0,0,0,0,0,0⟩]))
theorem subP21 : checkTree kOuterStrong ⟨288358400000,301465600000,301465600000,314572800000⟩ subT21 = true := by decide +kernel
def nodeT22 : KDTree := .splitY nodeT20 subT21
theorem nodeP22 : checkTree kOuterStrong ⟨288358400000,301465600000,288358400000,314572800000⟩ nodeT22 = true := splitY_compose nodeP20 subP21
def subT23 : KDTree := (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,15625,131645,0,0,0,0,0,0⟩,⟨1,42251,109380,0,0,0,0,0,0⟩])))))) (.splitY (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,15465,131021,0,0,0,0,0,0⟩,⟨1,41894,109064,0,0,0,0,0,0⟩])))) (.splitY (.splitX (.splitX .drop (.arc [⟨0,15384,130715,0,0,0,0,0,0⟩,⟨1,41714,108906,0,0,0,0,0,0⟩])) (.arc [⟨0,15384,130715,0,0,0,0,0,0⟩,⟨1,41624,108906,0,0,0,0,0,0⟩])) (.arc [⟨0,15465,131021,0,0,0,0,0,0⟩,⟨1,41804,109064,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX (.splitX .drop (.arc [⟨0,15545,131331,0,0,0,0,0,0⟩,⟨1,42073,109222,0,0,0,0,0,0⟩])) (.arc [⟨0,15545,131331,0,0,0,0,0,0⟩,⟨1,41983,109222,0,0,0,0,0,0⟩])) (.arc [⟨0,15625,131645,0,0,0,0,0,0⟩,⟨1,42162,109380,0,0,0,0,0,0⟩])) (.arc [⟨0,15625,131331,0,0,0,0,0,0⟩,⟨1,41804,109222,0,0,0,0,0,0⟩]))))
theorem subP23 : checkTree kOuterStrong ⟨301465600000,304742400000,288358400000,289996800000⟩ subT23 = true := by decide +kernel
def subT24 : KDTree := (.splitX (.splitY (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.arc [⟨0,15786,132446,0,0,0,0,0,0⟩,⟨1,42605,109778,0,0,0,0,0,0⟩]))))) (.splitY (.splitX (.splitX .drop (.arc [⟨0,15706,131962,0,0,0,0,0,0⟩,⟨1,42428,109539,0,0,0,0,0,0⟩])) (.arc [⟨0,15706,131962,0,0,0,0,0,0⟩,⟨1,42340,109539,0,0,0,0,0,0⟩])) (.arc [⟨0,15786,132284,0,0,0,0,0,0⟩,⟨1,42517,109698,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX (.splitY .drop (.splitX .drop (.arc [⟨0,15867,132774,0,0,0,0,0,0⟩,⟨1,42781,109939,0,0,0,0,0,0⟩]))) (.arc [⟨0,15867,132609,0,0,0,0,0,0⟩,⟨1,42693,109858,0,0,0,0,0,0⟩])) (.arc [⟨0,15947,132939,0,0,0,0,0,0⟩,⟨1,42869,110019,0,0,0,0,0,0⟩])) (.arc [⟨0,15947,132609,0,0,0,0,0,0⟩,⟨1,42517,109858,0,0,0,0,0,0⟩]))) (.arc [⟨0,15947,131962,0,0,0,0,0,0⟩,⟨1,42162,109539,0,0,0,0,0,0⟩]))
theorem subP24 : checkTree kOuterStrong ⟨301465600000,304742400000,289996800000,291635200000⟩ subT24 = true := by decide +kernel
def nodeT25 : KDTree := .splitY subT23 subT24
theorem nodeP25 : checkTree kOuterStrong ⟨301465600000,304742400000,288358400000,291635200000⟩ nodeT25 = true := splitY_compose subP23 subP24
def subT26 : KDTree := (.arc [⟨0,15947,130715,0,0,0,0,0,0⟩,⟨1,41444,108906,0,0,0,0,0,0⟩])
theorem subP26 : checkTree kOuterStrong ⟨304742400000,308019200000,288358400000,291635200000⟩ subT26 = true := by decide +kernel
def nodeT27 : KDTree := .splitX nodeT25 subT26
theorem nodeP27 : checkTree kOuterStrong ⟨301465600000,308019200000,288358400000,291635200000⟩ nodeT27 = true := splitX_compose nodeP25 subP26
def subT28 : KDTree := (.arc [⟨0,16591,133274,0,0,0,0,0,0⟩,⟨1,42869,110180,0,0,0,0,0,0⟩])
theorem subP28 : checkTree kOuterStrong ⟨301465600000,308019200000,291635200000,294912000000⟩ subT28 = true := by decide +kernel
def nodeT29 : KDTree := .splitY nodeT27 subT28
theorem nodeP29 : checkTree kOuterStrong ⟨301465600000,308019200000,288358400000,294912000000⟩ nodeT29 = true := splitY_compose nodeP27 subP28
def subT30 : KDTree := (.arc [⟨0,16591,130715,0,0,0,0,0,0⟩,⟨1,39971,108906,0,0,0,0,0,0⟩])
theorem subP30 : checkTree kOuterStrong ⟨308019200000,314572800000,288358400000,294912000000⟩ subT30 = true := by decide +kernel
def nodeT31 : KDTree := .splitX nodeT29 subT30
theorem nodeP31 : checkTree kOuterStrong ⟨301465600000,314572800000,288358400000,294912000000⟩ nodeT31 = true := splitX_compose nodeP29 subP30
def subT32 : KDTree := (.arc [⟨0,17880,136136,0,0,0,0,0,0⟩,⟨1,42869,111487,0,0,0,0,0,0⟩])
theorem subP32 : checkTree kOuterStrong ⟨301465600000,314572800000,294912000000,301465600000⟩ subT32 = true := by decide +kernel
def nodeT33 : KDTree := .splitY nodeT31 subT32
theorem nodeP33 : checkTree kOuterStrong ⟨301465600000,314572800000,288358400000,301465600000⟩ nodeT33 = true := splitY_compose nodeP31 subP32
def subT34 : KDTree := (.arc [⟨0,20468,136611,0,0,0,0,0,0⟩,⟨1,42869,114211,0,0,0,0,0,0⟩])
theorem subP34 : checkTree kOuterStrong ⟨301465600000,314572800000,301465600000,314572800000⟩ subT34 = true := by decide +kernel
def nodeT35 : KDTree := .splitY nodeT33 subT34
theorem nodeP35 : checkTree kOuterStrong ⟨301465600000,314572800000,288358400000,314572800000⟩ nodeT35 = true := splitY_compose nodeP33 subP34
def nodeT36 : KDTree := .splitX nodeT22 nodeT35
theorem nodeP36 : checkTree kOuterStrong ⟨288358400000,314572800000,288358400000,314572800000⟩ nodeT36 = true := splitX_compose nodeP22 nodeP35
def nodeT37 : KDTree := .splitY nodeT15 nodeT36
theorem nodeP37 : checkTree kOuterStrong ⟨288358400000,314572800000,262144000000,314572800000⟩ nodeT37 = true := splitY_compose nodeP15 nodeP36
def nodeT38 : KDTree := .splitX subT4 nodeT37
theorem nodeP38 : checkTree kOuterStrong ⟨262144000000,314572800000,262144000000,314572800000⟩ nodeT38 = true := splitX_compose subP4 nodeP37
def nodeT39 : KDTree := .splitX subT3 nodeT38
theorem nodeP39 : checkTree kOuterStrong ⟨209715200000,314572800000,262144000000,314572800000⟩ nodeT39 = true := splitX_compose subP3 nodeP38
def nodeT40 : KDTree := .splitY subT2 nodeT39
theorem nodeP40 : checkTree kOuterStrong ⟨209715200000,314572800000,209715200000,314572800000⟩ nodeT40 = true := splitY_compose subP2 nodeP39
def subT41 : KDTree := (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,30982,136611,0,0,0,0,0,0⟩,⟨1,48174,120220,0,0,0,0,0,0⟩])) .drop))
theorem subP41 : checkTree kOuterStrong ⟨209715200000,314572800000,314572800000,419430400000⟩ subT41 = true := by decide +kernel
def nodeT42 : KDTree := .splitY nodeT40 subT41
theorem nodeP42 : checkTree kOuterStrong ⟨209715200000,314572800000,209715200000,419430400000⟩ nodeT42 = true := splitY_compose nodeP40 subP41
def subT43 : KDTree := (.splitX (.splitY (.splitX .drop (.splitX (.splitY .drop (.splitY (.splitX .drop (.arc [⟨1,13323,87819,0,0,0,0,0,0⟩])) (.arc [⟨0,5084,101811,0,0,0,0,0,0⟩,⟨1,20295,89666,0,0,0,0,0,0⟩]))) (.arc [⟨1,4666,84243,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX .drop (.splitX .drop (.splitY .drop (.arc [⟨0,7630,106859,0,0,0,0,0,0⟩,⟨1,25439,93495,0,0,0,0,0,0⟩])))) (.splitX (.splitX .drop (.splitY .drop (.splitX .drop (.splitY .drop (.splitX .drop (.arc [⟨0,10181,113916,0,0,0,0,0,0⟩,⟨1,30701,98581,0,0,0,0,0,0⟩])))))) (.splitY (.splitX (.splitX .drop (.splitY .drop (.arc [⟨0,8905,110973,0,0,0,0,0,0⟩,⟨1,27661,96502,0,0,0,0,0,0⟩]))) (.arc [⟨0,8905,109565,0,0,0,0,0,0⟩,⟨1,25439,95485,0,0,0,0,0,0⟩])) (.arc [⟨0,10181,112421,0,0,0,0,0,0⟩,⟨1,29722,97533,0,0,0,0,0,0⟩])))) (.arc [⟨0,10181,104280,0,0,0,0,0,0⟩,⟨1,20295,91557,0,0,0,0,0,0⟩]))) (.arc [⟨1,9342,84243,0,0,0,0,0,0⟩]))
theorem subP43 : checkTree kOuterStrong ⟨314572800000,419430400000,209715200000,262144000000⟩ subT43 = true := by decide +kernel
def subT44 : KDTree := (.splitY (.splitX (.splitX (.splitY (.splitY (.splitX .drop (.splitX (.splitY .drop (.splitY (.splitX .drop (.arc [⟨0,11139,117060,0,0,0,0,0,0⟩,⟨1,32575,100728,0,0,0,0,0,0⟩])) (.arc [⟨0,11458,117883,0,0,0,0,0,0⟩,⟨1,33474,101276,0,0,0,0,0,0⟩]))) (.arc [⟨0,11458,115460,0,0,0,0,0,0⟩,⟨1,31652,99645,0,0,0,0,0,0⟩]))) (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitX .drop (.arc [⟨0,11778,118723,0,0,0,0,0,0⟩,⟨1,33915,101829,0,0,0,0,0,0⟩]))) (.splitX (.splitX .drop (.arc [⟨0,12098,119581,0,0,0,0,0,0⟩,⟨1,34781,102387,0,0,0,0,0,0⟩])) (.arc [⟨0,12098,119581,0,0,0,0,0,0⟩,⟨1,34351,102387,0,0,0,0,0,0⟩])))) (.splitX (.splitX .drop (.splitY .drop (.arc [⟨0,12738,121355,0,0,0,0,0,0⟩,⟨1,36042,103518,0,0,0,0,0,0⟩]))) (.arc [⟨0,12738,120457,0,0,0,0,0,0⟩,⟨1,35206,102950,0,0,0,0,0,0⟩]))) (.arc [⟨0,12738,118723,0,0,0,0,0,0⟩,⟨1,33474,101829,0,0,0,0,0,0⟩]))) (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX .drop (.arc [⟨0,12898,122274,0,0,0,0,0,0⟩,⟨1,36453,104092,0,0,0,0,0,0⟩])) (.arc [⟨0,13058,122743,0,0,0,0,0,0⟩,⟨1,36860,104381,0,0,0,0,0,0⟩])) (.arc [⟨0,13058,122274,0,0,0,0,0,0⟩,⟨1,36042,104092,0,0,0,0,0,0⟩])) (.arc [⟨0,13379,123218,0,0,0,0,0,0⟩,⟨1,36860,104672,0,0,0,0,0,0⟩])) (.arc [⟨0,13379,122274,0,0,0,0,0,0⟩,⟨1,35206,104092,0,0,0,0,0,0⟩])) (.arc [⟨0,14020,124187,0,0,0,0,0,0⟩,⟨1,36860,105257,0,0,0,0,0,0⟩])) (.arc [⟨0,14020,122274,0,0,0,0,0,0⟩,⟨1,33474,104092,0,0,0,0,0,0⟩])) (.arc [⟨0,15304,126214,0,0,0,0,0,0⟩,⟨1,36860,106447,0,0,0,0,0,0⟩]))) (.arc [⟨0,15304,115460,0,0,0,0,0,0⟩,⟨1,29722,99645,0,0,0,0,0,0⟩])) (.arc [⟨1,20295,99645,0,0,0,0,0,0⟩])) (.arc [⟨0,20468,126098,0,0,0,0,0,0⟩,⟨1,36860,108906,0,0,0,0,0,0⟩]))
theorem subP44 : checkTree kOuterStrong ⟨314572800000,367001600000,262144000000,314572800000⟩ subT44 = true := by decide +kernel
def subT45 : KDTree := (.arc [⟨1,18767,99645,0,0,0,0,0,0⟩])
theorem subP45 : checkTree kOuterStrong ⟨367001600000,419430400000,262144000000,314572800000⟩ subT45 = true := by decide +kernel
def nodeT46 : KDTree := .splitX subT44 subT45
theorem nodeP46 : checkTree kOuterStrong ⟨314572800000,419430400000,262144000000,314572800000⟩ nodeT46 = true := splitX_compose subP44 subP45
def nodeT47 : KDTree := .splitY subT43 nodeT46
theorem nodeP47 : checkTree kOuterStrong ⟨314572800000,419430400000,209715200000,314572800000⟩ nodeT47 = true := splitY_compose subP43 nodeP46
def subT48 : KDTree := (.arc [⟨1,38239,118841,0,0,0,0,0,0⟩])
theorem subP48 : checkTree kOuterStrong ⟨314572800000,419430400000,314572800000,419430400000⟩ subT48 = true := by decide +kernel
def nodeT49 : KDTree := .splitY nodeT47 subT48
theorem nodeP49 : checkTree kOuterStrong ⟨314572800000,419430400000,209715200000,419430400000⟩ nodeT49 = true := splitY_compose nodeP47 subP48
def nodeT50 : KDTree := .splitX nodeT42 nodeT49
theorem nodeP50 : checkTree kOuterStrong ⟨209715200000,419430400000,209715200000,419430400000⟩ nodeT50 = true := splitX_compose nodeP42 nodeP49
def nodeT51 : KDTree := .splitY subT1 nodeT50
theorem nodeP51 : checkTree kOuterStrong ⟨209715200000,419430400000,0,419430400000⟩ nodeT51 = true := splitY_compose subP1 nodeP50
def nodeT52 : KDTree := .splitX subT0 nodeT51
theorem nodeP52 : checkTree kOuterStrong ⟨0,419430400000,0,419430400000⟩ nodeT52 = true := splitX_compose subP0 nodeP51
def subT53 : KDTree := (.splitX .drop (.splitY (.splitY (.splitX .drop (.splitY (.arc [⟨0,53302,115217,0,0,0,0,0,0⟩,⟨1,48524,118841,0,0,0,0,0,0⟩]) .drop)) .drop) .drop))
theorem subP53 : checkTree kOuterStrong ⟨0,419430400000,419430400000,838860800000⟩ subT53 = true := by decide +kernel
def nodeT54 : KDTree := .splitY nodeT52 subT53
theorem nodeP54 : checkTree kOuterStrong ⟨0,419430400000,0,838860800000⟩ nodeT54 = true := splitY_compose nodeP52 subP53
def subT55 : KDTree := (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,47497,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩])) (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,47497,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩]))) (.splitX (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,59311,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩])) (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,59311,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩])))) (.splitY (.splitX (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,47497,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩])) (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,47497,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩]))) (.splitX (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,59311,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩])) (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,59311,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩]))))) (.splitX (.splitY (.splitX (.splitY (.arc [⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩])) (.splitY (.arc [⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩]))) (.arc [⟨0,0,79146,0,0,0,0,0,0⟩,⟨1,0,71151,0,0,0,0,0,0⟩])) (.splitY (.splitX (.splitY (.arc [⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩])) (.splitY (.arc [⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩]))) (.arc [⟨0,0,62149,0,0,0,0,0,0⟩,⟨1,0,71151,0,0,0,0,0,0⟩]))))
theorem subP55 : checkTree kOuterStrong ⟨419430400000,629145600000,0,209715200000⟩ subT55 = true := by decide +kernel
def subT56 : KDTree := (.splitY (.arc [⟨1,9342,84243,0,0,0,0,0,0⟩]) (.arc [⟨1,18767,97677,0,0,0,0,0,0⟩]))
theorem subP56 : checkTree kOuterStrong ⟨419430400000,524288000000,209715200000,314572800000⟩ subT56 = true := by decide +kernel
def subT57 : KDTree := (.arc [⟨0,41863,103778,0,0,0,0,0,0⟩,⟨1,38239,108555,0,0,0,0,0,0⟩])
theorem subP57 : checkTree kOuterStrong ⟨419430400000,471859200000,314572800000,419430400000⟩ subT57 = true := by decide +kernel
def subT58 : KDTree := (.splitX (.arc [⟨1,28364,103205,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨1,23538,97677,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,30982,94671,0,0,0,0,0,0⟩,⟨1,28364,100465,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,28325,91504,0,0,0,0,0,0⟩,⟨1,25944,97677,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,30982,93097,0,0,0,0,0,0⟩,⟨1,28364,99077,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,29651,91504,0,0,0,0,0,0⟩,⟨1,27152,97677,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,30982,92303,0,0,0,0,0,0⟩,⟨1,28364,98378,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,30315,91504,0,0,0,0,0,0⟩,⟨1,27758,97677,0,0,0,0,0,0⟩]) .drop))))))))
theorem subP58 : checkTree kOuterStrong ⟨471859200000,524288000000,314572800000,367001600000⟩ subT58 = true := by decide +kernel
def subT59 : KDTree := (.arc [⟨0,36366,97768,0,0,0,0,0,0⟩,⟨1,33260,103205,0,0,0,0,0,0⟩])
theorem subP59 : checkTree kOuterStrong ⟨471859200000,498073600000,367001600000,393216000000⟩ subT59 = true := by decide +kernel
def subT60 : KDTree := (.arc [⟨0,39099,100801,0,0,0,0,0,0⟩,⟨1,35738,105900,0,0,0,0,0,0⟩])
theorem subP60 : checkTree kOuterStrong ⟨471859200000,484966400000,393216000000,406323200000⟩ subT60 = true := by decide +kernel
def subT61 : KDTree := (.splitY (.arc [⟨0,40477,102296,0,0,0,0,0,0⟩,⟨1,36985,107233,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,41169,103039,0,0,0,0,0,0⟩,⟨1,37611,107895,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,41863,103409,0,0,0,0,0,0⟩,⟨1,38239,108226,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,41516,103039,0,0,0,0,0,0⟩,⟨1,37925,107895,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,41863,103224,0,0,0,0,0,0⟩,⟨1,38239,108060,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,41689,103039,0,0,0,0,0,0⟩,⟨1,38082,107895,0,0,0,0,0,0⟩]) .drop))))) (.splitY (.splitX (.arc [⟨0,41169,102668,0,0,0,0,0,0⟩,⟨1,37611,107564,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,40823,102296,0,0,0,0,0,0⟩,⟨1,37298,107233,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,41169,102482,0,0,0,0,0,0⟩,⟨1,37611,107398,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,40996,102296,0,0,0,0,0,0⟩,⟨1,37455,107233,0,0,0,0,0,0⟩]) .drop)))) (.splitX (.splitY (.splitX (.arc [⟨0,41516,102854,0,0,0,0,0,0⟩,⟨1,37925,107730,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,41342,102668,0,0,0,0,0,0⟩,⟨1,37768,107564,0,0,0,0,0,0⟩]) .drop)) .drop) .drop))))
theorem subP61 : checkTree kOuterStrong ⟨471859200000,478412800000,406323200000,419430400000⟩ subT61 = true := by decide +kernel
def subT62 : KDTree := (.splitY (.splitX (.splitY (.arc [⟨0,39787,101551,0,0,0,0,0,0⟩,⟨1,36361,106568,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,40477,101924,0,0,0,0,0,0⟩,⟨1,36985,106900,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,40132,101551,0,0,0,0,0,0⟩,⟨1,36673,106568,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,40304,101737,0,0,0,0,0,0⟩,⟨1,36829,106734,0,0,0,0,0,0⟩]) .drop) .drop)))) (.splitY (.splitX (.arc [⟨0,39787,101177,0,0,0,0,0,0⟩,⟨1,36361,106234,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,39443,100801,0,0,0,0,0,0⟩,⟨1,36049,105900,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,39615,100989,0,0,0,0,0,0⟩,⟨1,36205,106067,0,0,0,0,0,0⟩]) .drop) .drop))) (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,39959,101364,0,0,0,0,0,0⟩,⟨1,36517,106401,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop))) (.splitX (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,40823,102110,0,0,0,0,0,0⟩,⟨1,37298,107067,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,40650,101924,0,0,0,0,0,0⟩,⟨1,37142,106900,0,0,0,0,0,0⟩]) .drop)) .drop) .drop) .drop) .drop))
theorem subP62 : checkTree kOuterStrong ⟨478412800000,484966400000,406323200000,419430400000⟩ subT62 = true := by decide +kernel
def nodeT63 : KDTree := .splitX subT61 subT62
theorem nodeP63 : checkTree kOuterStrong ⟨471859200000,484966400000,406323200000,419430400000⟩ nodeT63 = true := splitX_compose subP61 subP62
def nodeT64 : KDTree := .splitY subT60 nodeT63
theorem nodeP64 : checkTree kOuterStrong ⟨471859200000,484966400000,393216000000,419430400000⟩ nodeT64 = true := splitY_compose subP60 nodeP63
def subT65 : KDTree := (.splitX (.splitY (.arc [⟨0,37729,99292,0,0,0,0,0,0⟩,⟨1,34496,104558,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,38413,100049,0,0,0,0,0,0⟩,⟨1,35116,105230,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,39099,100426,0,0,0,0,0,0⟩,⟨1,35738,105565,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,38756,100049,0,0,0,0,0,0⟩,⟨1,35427,105230,0,0,0,0,0,0⟩]) .drop))) (.splitY (.splitX (.arc [⟨0,38413,99671,0,0,0,0,0,0⟩,⟨1,35116,104894,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,38070,99482,0,0,0,0,0,0⟩,⟨1,34806,104726,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,37899,99292,0,0,0,0,0,0⟩,⟨1,34651,104558,0,0,0,0,0,0⟩]) .drop)) .drop)) .drop))) (.splitY (.splitX (.splitY (.arc [⟨0,37046,98532,0,0,0,0,0,0⟩,⟨1,33877,103882,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,37387,98913,0,0,0,0,0,0⟩,⟨1,34186,104220,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,37729,99103,0,0,0,0,0,0⟩,⟨1,34496,104389,0,0,0,0,0,0⟩]) .drop)) (.splitY (.splitX (.arc [⟨0,37387,98722,0,0,0,0,0,0⟩,⟨1,34186,104051,0,0,0,0,0,0⟩]) .drop) .drop))) (.splitY (.splitX (.splitY (.arc [⟨0,36706,98151,0,0,0,0,0,0⟩,⟨1,33568,103544,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,37046,98341,0,0,0,0,0,0⟩,⟨1,33877,103713,0,0,0,0,0,0⟩]) .drop)) (.splitY (.splitX (.arc [⟨0,36706,97959,0,0,0,0,0,0⟩,⟨1,33568,103374,0,0,0,0,0,0⟩]) .drop) .drop)) .drop)) .drop))
theorem subP65 : checkTree kOuterStrong ⟨484966400000,498073600000,393216000000,406323200000⟩ subT65 = true := by decide +kernel
def subT66 : KDTree := (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,39271,100614,0,0,0,0,0,0⟩,⟨1,35893,105733,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop)
theorem subP66 : checkTree kOuterStrong ⟨484966400000,498073600000,406323200000,419430400000⟩ subT66 = true := by decide +kernel
def nodeT67 : KDTree := .splitY subT65 subT66
theorem nodeP67 : checkTree kOuterStrong ⟨484966400000,498073600000,393216000000,419430400000⟩ nodeT67 = true := splitY_compose subP65 subP66
def nodeT68 : KDTree := .splitX nodeT64 nodeT67
theorem nodeP68 : checkTree kOuterStrong ⟨471859200000,498073600000,393216000000,419430400000⟩ nodeT68 = true := splitX_compose nodeP64 nodeP67
def nodeT69 : KDTree := .splitY subT59 nodeT68
theorem nodeP69 : checkTree kOuterStrong ⟨471859200000,498073600000,367001600000,419430400000⟩ nodeT69 = true := splitY_compose subP59 nodeP68
def subT70 : KDTree := (.splitY (.splitX (.arc [⟨0,33661,96228,0,0,0,0,0,0⟩,⟨1,30802,101840,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,32318,94671,0,0,0,0,0,0⟩,⟨1,29581,100465,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,33661,95452,0,0,0,0,0,0⟩,⟨1,30802,101154,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,32989,94671,0,0,0,0,0,0⟩,⟨1,30191,100465,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,33661,95062,0,0,0,0,0,0⟩,⟨1,30802,100810,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,33325,94671,0,0,0,0,0,0⟩,⟨1,30497,100465,0,0,0,0,0,0⟩]) .drop)))))) (.splitX (.splitY (.arc [⟨0,35010,96228,0,0,0,0,0,0⟩,⟨1,32028,101840,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,35687,97000,0,0,0,0,0,0⟩,⟨1,32643,102524,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,36026,97385,0,0,0,0,0,0⟩,⟨1,32951,102865,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,35348,96615,0,0,0,0,0,0⟩,⟨1,32336,102183,0,0,0,0,0,0⟩]) .drop) .drop) .drop))) (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,34335,95840,0,0,0,0,0,0⟩,⟨1,31415,101498,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,33998,95452,0,0,0,0,0,0⟩,⟨1,31108,101154,0,0,0,0,0,0⟩]) .drop)) (.splitX (.splitY (.arc [⟨0,34672,95840,0,0,0,0,0,0⟩,⟨1,31722,101498,0,0,0,0,0,0⟩]) .drop) .drop)) .drop) .drop)))
theorem subP70 : checkTree kOuterStrong ⟨498073600000,511180800000,367001600000,393216000000⟩ subT70 = true := by decide +kernel
def subT71 : KDTree := (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,32318,93886,0,0,0,0,0,0⟩,⟨1,29581,99773,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,31649,93097,0,0,0,0,0,0⟩,⟨1,28972,99077,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,32318,93492,0,0,0,0,0,0⟩,⟨1,29581,99425,0,0,0,0,0,0⟩]) .drop))) (.splitX (.splitY (.splitX (.arc [⟨0,32989,94279,0,0,0,0,0,0⟩,⟨1,30191,100119,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,32653,93886,0,0,0,0,0,0⟩,⟨1,29886,99773,0,0,0,0,0,0⟩]) .drop)) .drop) .drop)) (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,31315,92700,0,0,0,0,0,0⟩,⟨1,28668,98728,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop) .drop)) .drop)
theorem subP71 : checkTree kOuterStrong ⟨511180800000,524288000000,367001600000,393216000000⟩ subT71 = true := by decide +kernel
def nodeT72 : KDTree := .splitX subT70 subT71
theorem nodeP72 : checkTree kOuterStrong ⟨498073600000,524288000000,367001600000,393216000000⟩ nodeT72 = true := splitX_compose subP70 subP71
def subT73 : KDTree := .drop
theorem subP73 : checkTree kOuterStrong ⟨498073600000,524288000000,393216000000,419430400000⟩ subT73 = true := by decide +kernel
def nodeT74 : KDTree := .splitY nodeT72 subT73
theorem nodeP74 : checkTree kOuterStrong ⟨498073600000,524288000000,367001600000,419430400000⟩ nodeT74 = true := splitY_compose nodeP72 subP73
def nodeT75 : KDTree := .splitX nodeT69 nodeT74
theorem nodeP75 : checkTree kOuterStrong ⟨471859200000,524288000000,367001600000,419430400000⟩ nodeT75 = true := splitX_compose nodeP69 nodeP74
def nodeT76 : KDTree := .splitY subT58 nodeT75
theorem nodeP76 : checkTree kOuterStrong ⟨471859200000,524288000000,314572800000,419430400000⟩ nodeT76 = true := splitY_compose subP58 nodeP75
def nodeT77 : KDTree := .splitX subT57 nodeT76
theorem nodeP77 : checkTree kOuterStrong ⟨419430400000,524288000000,314572800000,419430400000⟩ nodeT77 = true := splitX_compose subP57 nodeP76
def nodeT78 : KDTree := .splitY subT56 nodeT77
theorem nodeP78 : checkTree kOuterStrong ⟨419430400000,524288000000,209715200000,419430400000⟩ nodeT78 = true := splitY_compose subP56 nodeP77
def subT79 : KDTree := (.splitX (.splitY (.arc [⟨1,9342,84243,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨1,18767,91934,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,15304,77933,0,0,0,0,0,0⟩,⟨1,14039,85927,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,20468,81485,0,0,0,0,0,0⟩,⟨1,18767,88967,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,17880,79724,0,0,0,0,0,0⟩,⟨1,16399,87457,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,16591,77933,0,0,0,0,0,0⟩,⟨1,15218,85927,0,0,0,0,0,0⟩]) .drop)) (.splitX (.splitY (.arc [⟨0,19173,79724,0,0,0,0,0,0⟩,⟨1,17582,87457,0,0,0,0,0,0⟩]) .drop) .drop)))))) (.splitY (.splitX (.arc [⟨0,10181,70409,0,0,0,0,0,0⟩,⟨1,9342,79592,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,5084,66388,0,0,0,0,0,0⟩,⟨1,4666,76273,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,2541,62149,0,0,0,0,0,0⟩,⟨1,2333,72835,0,0,0,0,0,0⟩]) .drop)) (.splitX (.splitY (.splitX (.arc [⟨0,7630,68424,0,0,0,0,0,0⟩,⟨1,7002,77946,0,0,0,0,0,0⟩]) .drop) .drop) .drop))) (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,12738,74248,0,0,0,0,0,0⟩,⟨1,11688,82806,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,15304,76108,0,0,0,0,0,0⟩,⟨1,14039,84377,0,0,0,0,0,0⟩]) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,11458,72350,0,0,0,0,0,0⟩,⟨1,10514,81211,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) .drop) .drop)))
theorem subP79 : checkTree kOuterStrong ⟨524288000000,629145600000,209715200000,314572800000⟩ subT79 = true := by decide +kernel
def subT80 : KDTree := (.splitY (.splitX (.arc [⟨0,25689,88257,0,0,0,0,0,0⟩,⟨1,23538,94835,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,23070,84921,0,0,0,0,0,0⟩,⟨1,21147,91934,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,25689,86601,0,0,0,0,0,0⟩,⟨1,23538,93392,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,24377,85764,0,0,0,0,0,0⟩,⟨1,22341,92665,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,23723,84921,0,0,0,0,0,0⟩,⟨1,21743,91934,0,0,0,0,0,0⟩]) .drop)) .drop)))) (.splitX (.splitY (.splitX (.arc [⟨0,28325,89891,0,0,0,0,0,0⟩,⟨1,25944,96263,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,27004,88257,0,0,0,0,0,0⟩,⟨1,24739,94835,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,27664,89077,0,0,0,0,0,0⟩,⟨1,25341,95551,0,0,0,0,0,0⟩]) .drop) .drop))) (.splitX (.splitY (.splitX (.arc [⟨0,29651,90700,0,0,0,0,0,0⟩,⟨1,27152,96971,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,28987,90296,0,0,0,0,0,0⟩,⟨1,26547,96617,0,0,0,0,0,0⟩]) .drop) .drop)) .drop) .drop)) (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,26346,87432,0,0,0,0,0,0⟩,⟨1,24138,94115,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop) .drop)))
theorem subP80 : checkTree kOuterStrong ⟨524288000000,550502400000,314572800000,367001600000⟩ subT80 = true := by decide +kernel
def subT81 : KDTree := (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,21768,83217,0,0,0,0,0,0⟩,⟨1,19955,90459,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,23070,84072,0,0,0,0,0,0⟩,⟨1,21147,91198,0,0,0,0,0,0⟩]) .drop)) .drop) .drop) .drop) .drop)
theorem subP81 : checkTree kOuterStrong ⟨550502400000,576716800000,314572800000,367001600000⟩ subT81 = true := by decide +kernel
def nodeT82 : KDTree := .splitX subT80 subT81
theorem nodeP82 : checkTree kOuterStrong ⟨524288000000,576716800000,314572800000,367001600000⟩ nodeT82 = true := splitX_compose subP80 subP81
def subT83 : KDTree := .drop
theorem subP83 : checkTree kOuterStrong ⟨524288000000,576716800000,367001600000,419430400000⟩ subT83 = true := by decide +kernel
def nodeT84 : KDTree := .splitY nodeT82 subT83
theorem nodeP84 : checkTree kOuterStrong ⟨524288000000,576716800000,314572800000,419430400000⟩ nodeT84 = true := splitY_compose nodeP82 subP83
def subT85 : KDTree := .drop
theorem subP85 : checkTree kOuterStrong ⟨576716800000,629145600000,314572800000,419430400000⟩ subT85 = true := by decide +kernel
def nodeT86 : KDTree := .splitX nodeT84 subT85
theorem nodeP86 : checkTree kOuterStrong ⟨524288000000,629145600000,314572800000,419430400000⟩ nodeT86 = true := splitX_compose nodeP84 subP85
def nodeT87 : KDTree := .splitY subT79 nodeT86
theorem nodeP87 : checkTree kOuterStrong ⟨524288000000,629145600000,209715200000,419430400000⟩ nodeT87 = true := splitY_compose subP79 nodeP86
def nodeT88 : KDTree := .splitX nodeT78 nodeT87
theorem nodeP88 : checkTree kOuterStrong ⟨419430400000,629145600000,209715200000,419430400000⟩ nodeT88 = true := splitX_compose nodeP78 nodeP87
def nodeT89 : KDTree := .splitY subT55 nodeT88
theorem nodeP89 : checkTree kOuterStrong ⟨419430400000,629145600000,0,419430400000⟩ nodeT89 = true := splitY_compose subP55 nodeP88
def subT90 : KDTree := (.splitY (.splitX (.splitY (.splitX (.splitY (.splitY (.arc [⟨0,0,41619,0,0,0,0,0,36365⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,41619,0,0,0,0,0,30981⟩,⟨1,0,43319,0,0,0,0,0,28363⟩])) (.splitY (.arc [⟨0,0,41619,0,0,0,0,0,25688⟩,⟨1,0,48523,0,0,0,0,0,23537⟩]) (.arc [⟨0,0,41619,0,0,0,0,0,20467⟩,⟨1,0,53874,0,0,0,0,0,18766⟩]))) (.splitY (.splitX (.splitY (.arc [⟨0,0,26364,0,0,0,0,0,26364⟩,⟨1,0,38238,0,0,0,0,0,33259⟩]) (.arc [⟨0,0,26364,0,0,0,0,0,26364⟩,⟨1,0,43319,0,0,0,0,0,28363⟩])) .drop) .drop)) (.splitX (.splitY (.splitY (.arc [⟨0,0,41619,0,0,0,0,0,15303⟩,⟨1,0,57433,0,0,0,0,0,14038⟩]) (.splitX (.arc [⟨1,0,65145,0,0,0,0,0,9341⟩]) .drop)) (.splitX (.splitY (.arc [⟨0,0,52799,0,0,0,0,0,5083⟩,⟨1,0,65522,0,0,0,0,0,4665⟩]) (.splitX (.splitY (.arc [⟨0,0,57642,0,0,0,0,0,2540⟩,⟨1,0,69259,0,0,0,0,0,2332⟩]) .drop) .drop)) .drop)) .drop)) .drop) .drop)
theorem subP90 : checkTree kOuterStrong ⟨629145600000,838860800000,0,419430400000⟩ subT90 = true := by decide +kernel
def nodeT91 : KDTree := .splitX nodeT89 subT90
theorem nodeP91 : checkTree kOuterStrong ⟨419430400000,838860800000,0,419430400000⟩ nodeT91 = true := splitX_compose nodeP89 subP90
def subT92 : KDTree := (.splitY (.arc [⟨0,47498,109582,0,0,0,0,0,0⟩,⟨1,43320,113759,0,0,0,0,0,0⟩]) (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,48214,109582,0,0,0,0,0,0⟩,⟨1,43964,113759,0,0,0,0,0,0⟩]) .drop)) .drop)) .drop))
theorem subP92 : checkTree kOuterStrong ⟨419430400000,445644800000,419430400000,471859200000⟩ subT92 = true := by decide +kernel
def subT93 : KDTree := (.arc [⟨0,44662,106703,0,0,0,0,0,0⟩,⟨1,40766,111174,0,0,0,0,0,0⟩])
theorem subP93 : checkTree kOuterStrong ⟨445644800000,458752000000,419430400000,432537600000⟩ subT93 = true := by decide +kernel
def subT94 : KDTree := (.splitY (.arc [⟨0,46075,108148,0,0,0,0,0,0⟩,⟨1,42039,112471,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,47498,108866,0,0,0,0,0,0⟩,⟨1,43320,113116,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,46785,108148,0,0,0,0,0,0⟩,⟨1,42679,112471,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,47141,108507,0,0,0,0,0,0⟩,⟨1,42999,112794,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,47320,108687,0,0,0,0,0,0⟩,⟨1,43160,112955,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,47409,108776,0,0,0,0,0,0⟩,⟨1,43240,113035,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,47230,108597,0,0,0,0,0,0⟩,⟨1,43080,112874,0,0,0,0,0,0⟩]) .drop) .drop) .drop))) (.splitY (.splitX (.splitY (.arc [⟨0,46963,108328,0,0,0,0,0,0⟩,⟨1,42839,112632,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,47052,108417,0,0,0,0,0,0⟩,⟨1,42919,112713,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,46874,108238,0,0,0,0,0,0⟩,⟨1,42759,112551,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) .drop)))))
theorem subP94 : checkTree kOuterStrong ⟨445644800000,452198400000,432537600000,445644800000⟩ subT94 = true := by decide +kernel
def subT95 : KDTree := (.splitY (.splitX (.arc [⟨0,46075,107427,0,0,0,0,0,0⟩,⟨1,42039,111823,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,45367,106703,0,0,0,0,0,0⟩,⟨1,41402,111174,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,45721,107065,0,0,0,0,0,0⟩,⟨1,41720,111499,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,45898,107246,0,0,0,0,0,0⟩,⟨1,41880,111661,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,45544,106884,0,0,0,0,0,0⟩,⟨1,41561,111337,0,0,0,0,0,0⟩]) .drop) .drop) .drop)))) (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,46430,107788,0,0,0,0,0,0⟩,⟨1,42359,112147,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,46607,107968,0,0,0,0,0,0⟩,⟨1,42519,112309,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,46696,108058,0,0,0,0,0,0⟩,⟨1,42599,112390,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,46518,107878,0,0,0,0,0,0⟩,⟨1,42439,112228,0,0,0,0,0,0⟩]) .drop) .drop) .drop))) (.splitY (.splitX (.splitY (.arc [⟨0,46252,107607,0,0,0,0,0,0⟩,⟨1,42199,111985,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,46341,107697,0,0,0,0,0,0⟩,⟨1,42279,112066,0,0,0,0,0,0⟩]) .drop) .drop)) .drop) .drop)) .drop) .drop))
theorem subP95 : checkTree kOuterStrong ⟨452198400000,458752000000,432537600000,445644800000⟩ subT95 = true := by decide +kernel
def nodeT96 : KDTree := .splitX subT94 subT95
theorem nodeP96 : checkTree kOuterStrong ⟨445644800000,458752000000,432537600000,445644800000⟩ nodeT96 = true := splitX_compose subP94 subP95
def nodeT97 : KDTree := .splitY subT93 nodeT96
theorem nodeP97 : checkTree kOuterStrong ⟨445644800000,458752000000,419430400000,445644800000⟩ nodeT97 = true := splitY_compose subP93 nodeP96
def subT98 : KDTree := (.splitY (.arc [⟨0,43258,105247,0,0,0,0,0,0⟩,⟨1,39499,109869,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,44662,105976,0,0,0,0,0,0⟩,⟨1,40766,110523,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,43958,105612,0,0,0,0,0,0⟩,⟨1,40132,110196,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,43608,105247,0,0,0,0,0,0⟩,⟨1,39815,109869,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43958,105429,0,0,0,0,0,0⟩,⟨1,40132,110033,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,43783,105247,0,0,0,0,0,0⟩,⟨1,39973,109869,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43958,105338,0,0,0,0,0,0⟩,⟨1,40132,109951,0,0,0,0,0,0⟩]) .drop))))) (.splitX (.splitY (.splitX (.arc [⟨0,44310,105794,0,0,0,0,0,0⟩,⟨1,40448,110360,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,44134,105612,0,0,0,0,0,0⟩,⟨1,40290,110196,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,44310,105703,0,0,0,0,0,0⟩,⟨1,40448,110278,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,44222,105612,0,0,0,0,0,0⟩,⟨1,40369,110196,0,0,0,0,0,0⟩]) .drop)))) (.splitX (.splitY (.splitX (.arc [⟨0,44486,105885,0,0,0,0,0,0⟩,⟨1,40607,110441,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,44398,105794,0,0,0,0,0,0⟩,⟨1,40528,110360,0,0,0,0,0,0⟩]) .drop)) .drop) .drop)) (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,44134,105521,0,0,0,0,0,0⟩,⟨1,40290,110114,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,44046,105429,0,0,0,0,0,0⟩,⟨1,40211,110033,0,0,0,0,0,0⟩]) .drop)) .drop) .drop) .drop)))))
theorem subP98 : checkTree kOuterStrong ⟨458752000000,465305600000,419430400000,432537600000⟩ subT98 = true := by decide +kernel
def subT99 : KDTree := (.splitX (.splitY (.arc [⟨0,42559,104514,0,0,0,0,0,0⟩,⟨1,38868,109213,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43258,104881,0,0,0,0,0,0⟩,⟨1,39499,109542,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,42908,104514,0,0,0,0,0,0⟩,⟨1,39183,109213,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43258,104697,0,0,0,0,0,0⟩,⟨1,39499,109378,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,43083,104514,0,0,0,0,0,0⟩,⟨1,39341,109213,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43258,104606,0,0,0,0,0,0⟩,⟨1,39499,109296,0,0,0,0,0,0⟩]) .drop)))))) (.splitY (.splitX (.arc [⟨0,42559,104146,0,0,0,0,0,0⟩,⟨1,38868,108885,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,42211,103778,0,0,0,0,0,0⟩,⟨1,38553,108555,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,42559,103962,0,0,0,0,0,0⟩,⟨1,38868,108720,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,42385,103778,0,0,0,0,0,0⟩,⟨1,38711,108555,0,0,0,0,0,0⟩]) .drop)))) (.splitX (.splitY (.splitX (.arc [⟨0,42908,104330,0,0,0,0,0,0⟩,⟨1,39183,109049,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,42734,104146,0,0,0,0,0,0⟩,⟨1,39026,108885,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,42908,104238,0,0,0,0,0,0⟩,⟨1,39183,108967,0,0,0,0,0,0⟩]) .drop))) (.splitX (.splitY (.splitX (.arc [⟨0,43083,104422,0,0,0,0,0,0⟩,⟨1,39341,109131,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,42734,104054,0,0,0,0,0,0⟩,⟨1,39026,108802,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop))))
theorem subP99 : checkTree kOuterStrong ⟨465305600000,471859200000,419430400000,425984000000⟩ subT99 = true := by decide +kernel
def subT100 : KDTree := (.splitX (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,43608,105064,0,0,0,0,0,0⟩,⟨1,39815,109705,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,43433,104881,0,0,0,0,0,0⟩,⟨1,39657,109542,0,0,0,0,0,0⟩]) (.splitX (.arc [⟨0,43608,104972,0,0,0,0,0,0⟩,⟨1,39815,109624,0,0,0,0,0,0⟩]) .drop))) (.splitX (.splitY (.splitX (.arc [⟨0,43783,105155,0,0,0,0,0,0⟩,⟨1,39973,109787,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,43433,104789,0,0,0,0,0,0⟩,⟨1,39657,109460,0,0,0,0,0,0⟩]) .drop) .drop) .drop) .drop)) .drop) .drop)
theorem subP100 : checkTree kOuterStrong ⟨465305600000,471859200000,425984000000,432537600000⟩ subT100 = true := by decide +kernel
def nodeT101 : KDTree := .splitY subT99 subT100
theorem nodeP101 : checkTree kOuterStrong ⟨465305600000,471859200000,419430400000,432537600000⟩ nodeT101 = true := splitY_compose subP99 subP100
def nodeT102 : KDTree := .splitX subT98 nodeT101
theorem nodeP102 : checkTree kOuterStrong ⟨458752000000,471859200000,419430400000,432537600000⟩ nodeT102 = true := splitX_compose subP98 nodeP101
def subT103 : KDTree := (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,45014,106340,0,0,0,0,0,0⟩,⟨1,41083,110849,0,0,0,0,0,0⟩]) (.splitX (.splitY (.arc [⟨0,45190,106522,0,0,0,0,0,0⟩,⟨1,41243,111011,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,44838,106158,0,0,0,0,0,0⟩,⟨1,40925,110686,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) .drop) .drop) .drop) .drop)
theorem subP103 : checkTree kOuterStrong ⟨458752000000,471859200000,432537600000,445644800000⟩ subT103 = true := by decide +kernel
def nodeT104 : KDTree := .splitY nodeT102 subT103
theorem nodeP104 : checkTree kOuterStrong ⟨458752000000,471859200000,419430400000,445644800000⟩ nodeT104 = true := splitY_compose nodeP102 subP103
def nodeT105 : KDTree := .splitX nodeT97 nodeT104
theorem nodeP105 : checkTree kOuterStrong ⟨445644800000,471859200000,419430400000,445644800000⟩ nodeT105 = true := splitX_compose nodeP97 nodeP104
def subT106 : KDTree := (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,47856,109224,0,0,0,0,0,0⟩,⟨1,43642,113438,0,0,0,0,0,0⟩]) (.splitY (.splitX .drop (.splitX .drop .drop)) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,47677,109045,0,0,0,0,0,0⟩,⟨1,43481,113277,0,0,0,0,0,0⟩]) (.splitY (.splitX (.arc [⟨0,47766,109135,0,0,0,0,0,0⟩,⟨1,43561,113357,0,0,0,0,0,0⟩]) .drop) .drop)) (.splitY (.splitX (.splitY (.arc [⟨0,47587,108956,0,0,0,0,0,0⟩,⟨1,43401,113196,0,0,0,0,0,0⟩]) .drop) .drop) .drop)) .drop)) .drop) .drop) .drop) .drop) .drop) .drop)
theorem subP106 : checkTree kOuterStrong ⟨445644800000,471859200000,445644800000,471859200000⟩ subT106 = true := by decide +kernel
def nodeT107 : KDTree := .splitY nodeT105 subT106
theorem nodeP107 : checkTree kOuterStrong ⟨445644800000,471859200000,419430400000,471859200000⟩ nodeT107 = true := splitY_compose nodeP105 subP106
def nodeT108 : KDTree := .splitX subT92 nodeT107
theorem nodeP108 : checkTree kOuterStrong ⟨419430400000,471859200000,419430400000,471859200000⟩ nodeT108 = true := splitX_compose subP92 nodeP107
def subT109 : KDTree := (.splitX .drop .drop)
theorem subP109 : checkTree kOuterStrong ⟨419430400000,471859200000,471859200000,524288000000⟩ subT109 = true := by decide +kernel
def nodeT110 : KDTree := .splitY nodeT108 subT109
theorem nodeP110 : checkTree kOuterStrong ⟨419430400000,471859200000,419430400000,524288000000⟩ nodeT110 = true := splitY_compose nodeP108 subP109
def subT111 : KDTree := (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.arc [⟨0,42211,103593,0,0,0,0,0,0⟩,⟨1,38553,108391,0,0,0,0,0,0⟩]) (.splitY (.arc [⟨0,42037,103409,0,0,0,0,0,0⟩,⟨1,38396,108226,0,0,0,0,0,0⟩]) .drop)) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop)
theorem subP111 : checkTree kOuterStrong ⟨471859200000,524288000000,419430400000,524288000000⟩ subT111 = true := by decide +kernel
def nodeT112 : KDTree := .splitX nodeT110 subT111
theorem nodeP112 : checkTree kOuterStrong ⟨419430400000,524288000000,419430400000,524288000000⟩ nodeT112 = true := splitX_compose nodeP110 subP111
def subT113 : KDTree := .drop
theorem subP113 : checkTree kOuterStrong ⟨419430400000,524288000000,524288000000,629145600000⟩ subT113 = true := by decide +kernel
def nodeT114 : KDTree := .splitY nodeT112 subT113
theorem nodeP114 : checkTree kOuterStrong ⟨419430400000,524288000000,419430400000,629145600000⟩ nodeT114 = true := splitY_compose nodeP112 subP113
def subT115 : KDTree := .drop
theorem subP115 : checkTree kOuterStrong ⟨524288000000,629145600000,419430400000,629145600000⟩ subT115 = true := by decide +kernel
def nodeT116 : KDTree := .splitX nodeT114 subT115
theorem nodeP116 : checkTree kOuterStrong ⟨419430400000,629145600000,419430400000,629145600000⟩ nodeT116 = true := splitX_compose nodeP114 subP115
def subT117 : KDTree := .drop
theorem subP117 : checkTree kOuterStrong ⟨419430400000,629145600000,629145600000,838860800000⟩ subT117 = true := by decide +kernel
def nodeT118 : KDTree := .splitY nodeT116 subT117
theorem nodeP118 : checkTree kOuterStrong ⟨419430400000,629145600000,419430400000,838860800000⟩ nodeT118 = true := splitY_compose nodeP116 subP117
def subT119 : KDTree := .drop
theorem subP119 : checkTree kOuterStrong ⟨629145600000,838860800000,419430400000,838860800000⟩ subT119 = true := by decide +kernel
def nodeT120 : KDTree := .splitX nodeT118 subT119
theorem nodeP120 : checkTree kOuterStrong ⟨419430400000,838860800000,419430400000,838860800000⟩ nodeT120 = true := splitX_compose nodeP118 subP119
def nodeT121 : KDTree := .splitY nodeT91 nodeT120
theorem nodeP121 : checkTree kOuterStrong ⟨419430400000,838860800000,0,838860800000⟩ nodeT121 = true := splitY_compose nodeP91 nodeP120
def nodeT122 : KDTree := .splitX nodeT54 nodeT121
theorem nodeP122 : checkTree kOuterStrong ⟨0,838860800000,0,838860800000⟩ nodeT122 = true := splitX_compose nodeP54 nodeP121

theorem proved : ∀ x y : ℝ, RealDomain kOuterStrong x y → (kOuterStrong.target : ℝ) * (2 * Real.pi) ≤ weightedMeasure kOuterStrong.sch x y :=
  cover_domain kOuterStrong nodeT122 nodeP122

end ElevenPilot.OuterStrong
