module

public import RadialRules

@[expose] public section
namespace ElevenPilot.Large

def subT0 : KDTree := .drop
theorem subP0 : checkTree kLarge ⟨0,209715200000,0,419430400000⟩ subT0 = true := by decide +kernel
def subT1 : KDTree := .drop
theorem subP1 : checkTree kLarge ⟨209715200000,314572800000,0,209715200000⟩ subT1 = true := by decide +kernel
def subT2 : KDTree := .drop
theorem subP2 : checkTree kLarge ⟨314572800000,340787200000,0,52428800000⟩ subT2 = true := by decide +kernel
def subT3 : KDTree := (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,41515⟩,⟨1,1528,38238,0,0,0,0,1528,37924⟩]) (.arc [⟨0,0,42210,0,0,0,0,0,41168⟩,⟨1,1528,38552,0,0,0,0,1528,37610⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,42558,0,0,0,0,0,40822⟩,⟨1,1528,38867,0,0,0,0,1528,37297⟩]) (.arc [⟨0,0,42907,0,0,0,0,0,40476⟩,⟨1,1528,39182,0,0,0,0,1528,36984⟩]))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,43257,0,0,0,0,0,40131⟩,⟨1,1528,39498,0,0,0,0,1528,36672⟩]) (.arc [⟨0,0,43607,0,0,0,0,0,39786⟩,⟨1,1528,39814,0,0,0,0,1528,36360⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,43957,0,0,0,0,0,39442⟩,⟨1,1528,40131,0,0,0,0,1528,36048⟩]) (.arc [⟨0,0,44309,0,0,0,0,0,39098⟩,⟨1,1528,40447,0,0,0,0,1528,35737⟩]))))))) (.arc [⟨0,0,41862,0,0,0,0,0,39098⟩,⟨1,0,38238,0,0,0,0,0,35737⟩]))
theorem subP3 : checkTree kLarge ⟨340787200000,367001600000,0,13107200000⟩ subT3 = true := by decide +kernel
def subT4 : KDTree := (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,44661,0,0,0,0,0,38755⟩,⟨1,1528,40765,0,0,0,0,1528,35426⟩]) (.arc [⟨0,0,45013,0,0,0,0,0,38412⟩,⟨1,1528,41082,0,0,0,0,1528,35115⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,45366,0,0,0,0,0,38069⟩,⟨1,1528,41401,0,0,0,0,1528,34805⟩]) (.arc [⟨0,0,45720,0,0,0,0,0,37728⟩,⟨1,1528,41719,0,0,0,0,1528,34495⟩]))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,46074,0,0,0,0,0,37386⟩,⟨1,1528,42038,0,0,0,0,1528,34185⟩]) (.arc [⟨0,0,46429,0,0,0,0,0,37045⟩,⟨1,1528,42358,0,0,0,0,1528,33876⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,46784,0,0,0,0,0,36705⟩,⟨1,1528,42678,0,0,0,0,1528,33567⟩]) (.arc [⟨0,0,47140,0,0,0,0,0,36365⟩,⟨1,1528,42998,0,0,0,0,1528,33259⟩]))))))) (.arc [⟨0,0,44661,0,0,0,0,0,36365⟩,⟨1,0,40765,0,0,0,0,0,33259⟩]))
theorem subP4 : checkTree kLarge ⟨340787200000,367001600000,13107200000,26214400000⟩ subT4 = true := by decide +kernel
def nodeT5 : KDTree := .splitY subT3 subT4
theorem nodeP5 : checkTree kLarge ⟨340787200000,367001600000,0,26214400000⟩ nodeT5 = true := splitY_compose subP3 subP4
def subT6 : KDTree := (.splitY (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,47497,0,0,0,0,0,36025⟩,⟨1,1528,43319,0,0,0,0,1528,32950⟩]) (.arc [⟨0,0,47855,0,0,0,0,0,35686⟩,⟨1,1528,43641,0,0,0,0,1528,32642⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,48213,0,0,0,0,0,35347⟩,⟨1,1528,43963,0,0,0,0,1528,32335⟩]) (.arc [⟨0,0,48571,0,0,0,0,0,35009⟩,⟨1,1528,44285,0,0,0,0,1528,32027⟩]))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.arc [⟨0,0,48931,0,0,0,0,0,34671⟩,⟨1,1528,44608,0,0,0,0,1528,31721⟩]) (.arc [⟨0,0,49291,0,0,0,0,0,34334⟩,⟨1,1528,44931,0,0,0,0,1528,31414⟩]))) (.splitX .drop (.splitY (.arc [⟨0,0,49652,0,0,0,0,0,33997⟩,⟨1,1528,45255,0,0,0,0,1528,31107⟩]) (.arc [⟨0,0,50013,0,0,0,0,0,33660⟩,⟨1,1528,45580,0,0,0,0,1528,30801⟩]))))))) (.arc [⟨0,0,47497,0,0,0,0,0,33660⟩,⟨1,0,43319,0,0,0,0,0,30801⟩])) (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,50376,0,0,0,0,0,32988⟩,⟨1,1528,45905,0,0,0,0,1528,30190⟩])) (.splitX .drop (.arc [⟨0,0,51102,0,0,0,0,0,32317⟩,⟨1,1528,46556,0,0,0,0,1528,29580⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,51832,0,0,0,0,0,31648⟩,⟨1,1528,47209,0,0,0,0,1528,28971⟩])) (.splitX .drop (.arc [⟨0,0,52565,0,0,0,0,0,30981⟩,⟨1,1528,47865,0,0,0,0,1528,28363⟩])))))) (.arc [⟨0,0,50376,0,0,0,0,0,30981⟩,⟨1,0,45905,0,0,0,0,0,28363⟩])))
theorem subP6 : checkTree kLarge ⟨340787200000,367001600000,26214400000,52428800000⟩ subT6 = true := by decide +kernel
def nodeT7 : KDTree := .splitY nodeT5 subT6
theorem nodeP7 : checkTree kLarge ⟨340787200000,367001600000,0,52428800000⟩ nodeT7 = true := splitY_compose nodeP5 subP6
def nodeT8 : KDTree := .splitX subT2 nodeT7
theorem nodeP8 : checkTree kLarge ⟨314572800000,367001600000,0,52428800000⟩ nodeT8 = true := splitX_compose subP2 nodeP7
def subT9 : KDTree := (.splitY (.splitX (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,39098⟩,⟨1,0,38238,0,0,0,0,0,35737⟩]) (.arc [⟨0,0,44661,0,0,0,0,0,36365⟩,⟨1,0,40765,0,0,0,0,0,33259⟩])) (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,39098⟩,⟨1,0,38238,0,0,0,0,0,35737⟩]) (.arc [⟨0,0,44661,0,0,0,0,0,36365⟩,⟨1,0,40765,0,0,0,0,0,33259⟩]))) (.splitX (.splitY (.arc [⟨0,0,47497,0,0,0,0,0,33660⟩,⟨1,0,43319,0,0,0,0,0,30801⟩]) (.arc [⟨0,0,50376,0,0,0,0,0,30981⟩,⟨1,0,45905,0,0,0,0,0,28363⟩])) (.splitY (.arc [⟨0,0,47497,0,0,0,0,0,33660⟩,⟨1,0,43319,0,0,0,0,0,30801⟩]) (.arc [⟨0,0,50376,0,0,0,0,0,30981⟩,⟨1,0,45905,0,0,0,0,0,28363⟩]))))
theorem subP9 : checkTree kLarge ⟨367001600000,419430400000,0,52428800000⟩ subT9 = true := by decide +kernel
def nodeT10 : KDTree := .splitX nodeT8 subT9
theorem nodeP10 : checkTree kLarge ⟨314572800000,419430400000,0,52428800000⟩ nodeT10 = true := splitX_compose nodeP8 subP9
def subT11 : KDTree := .drop
theorem subP11 : checkTree kLarge ⟨314572800000,340787200000,52428800000,104857600000⟩ subT11 = true := by decide +kernel
def subT12 : KDTree := (.splitY (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,53301,0,0,0,0,0,30314⟩,⟨1,1528,48523,0,0,0,0,1528,27757⟩])) (.splitX .drop (.arc [⟨0,0,54040,0,0,0,0,0,29650⟩,⟨1,1528,49183,0,0,0,0,1528,27151⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,54782,0,0,0,0,0,28986⟩,⟨1,1528,49846,0,0,0,0,1528,26546⟩])) (.splitX .drop (.arc [⟨0,0,55528,0,0,0,0,0,28324⟩,⟨1,1528,50511,0,0,0,0,1528,25943⟩])))))) (.arc [⟨0,0,53301,0,0,0,0,0,28324⟩,⟨1,0,48523,0,0,0,0,0,25943⟩])) (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,56277,0,0,0,0,0,27663⟩,⟨1,1528,51179,0,0,0,0,1528,25340⟩])) (.splitX .drop (.arc [⟨0,0,57030,0,0,0,0,0,27003⟩,⟨1,1528,51848,0,0,0,0,1528,24738⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,57786,0,0,0,0,0,26345⟩,⟨1,1528,52521,0,0,0,0,1528,24137⟩])) (.splitX .drop (.arc [⟨0,0,58547,0,0,0,0,0,25688⟩,⟨1,1528,53196,0,0,0,0,1528,23537⟩])))))) (.arc [⟨0,0,56277,0,0,0,0,0,25688⟩,⟨1,0,51179,0,0,0,0,0,23537⟩])))
theorem subP12 : checkTree kLarge ⟨340787200000,367001600000,52428800000,78643200000⟩ subT12 = true := by decide +kernel
def subT13 : KDTree := (.splitY (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,59311,0,0,0,0,0,25031⟩,⟨1,1528,53874,0,0,0,0,1528,22938⟩])) (.splitX .drop (.arc [⟨0,0,60079,0,0,0,0,0,24376⟩,⟨1,1528,54555,0,0,0,0,1528,22340⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,60851,0,0,0,0,0,23722⟩,⟨1,1528,55238,0,0,0,0,1528,21742⟩])) (.splitX .drop (.arc [⟨0,0,61627,0,0,0,0,0,23069⟩,⟨1,1528,55924,0,0,0,0,1528,21146⟩])))))) (.arc [⟨0,0,59311,0,0,0,0,0,23069⟩,⟨1,0,53874,0,0,0,0,0,21146⟩])) (.splitX (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,62407,0,0,0,0,0,22417⟩,⟨1,1528,56614,0,0,0,0,1528,20550⟩])) (.splitX .drop (.arc [⟨0,0,63192,0,0,0,0,0,21767⟩,⟨1,1528,57306,0,0,0,0,1528,19954⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,63982,0,0,0,0,0,21116⟩,⟨1,1528,58002,0,0,0,0,1528,19360⟩])) (.splitX .drop (.arc [⟨0,0,64776,0,0,0,0,0,20467⟩,⟨1,1528,58700,0,0,0,0,1528,18766⟩])))))) (.arc [⟨0,0,62407,0,0,0,0,0,20467⟩,⟨1,0,56614,0,0,0,0,0,18766⟩])))
theorem subP13 : checkTree kLarge ⟨340787200000,367001600000,78643200000,104857600000⟩ subT13 = true := by decide +kernel
def nodeT14 : KDTree := .splitY subT12 subT13
theorem nodeP14 : checkTree kLarge ⟨340787200000,367001600000,52428800000,104857600000⟩ nodeT14 = true := splitY_compose subP12 subP13
def nodeT15 : KDTree := .splitX subT11 nodeT14
theorem nodeP15 : checkTree kLarge ⟨314572800000,367001600000,52428800000,104857600000⟩ nodeT15 = true := splitX_compose subP11 nodeP14
def subT16 : KDTree := (.splitY (.splitX (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,28324⟩,⟨1,0,48523,0,0,0,0,0,25943⟩]) (.arc [⟨0,0,56277,0,0,0,0,0,25688⟩,⟨1,0,51179,0,0,0,0,0,23537⟩])) (.splitY (.arc [⟨0,0,53301,0,0,0,0,0,28324⟩,⟨1,0,48523,0,0,0,0,0,25943⟩]) (.arc [⟨0,0,56277,0,0,0,0,0,25688⟩,⟨1,0,51179,0,0,0,0,0,23537⟩]))) (.splitX (.splitY (.arc [⟨0,0,59311,0,0,0,0,0,23069⟩,⟨1,0,53874,0,0,0,0,0,21146⟩]) (.arc [⟨0,0,62407,0,0,0,0,0,20467⟩,⟨1,0,56614,0,0,0,0,0,18766⟩])) (.splitY (.arc [⟨0,0,59311,0,0,0,0,0,23069⟩,⟨1,0,53874,0,0,0,0,0,21146⟩]) (.arc [⟨0,0,62407,0,0,0,0,0,20467⟩,⟨1,0,56614,0,0,0,0,0,18766⟩]))))
theorem subP16 : checkTree kLarge ⟨367001600000,419430400000,52428800000,104857600000⟩ subT16 = true := by decide +kernel
def nodeT17 : KDTree := .splitX nodeT15 subT16
theorem nodeP17 : checkTree kLarge ⟨314572800000,419430400000,52428800000,104857600000⟩ nodeT17 = true := splitX_compose nodeP15 subP16
def nodeT18 : KDTree := .splitY nodeT10 nodeT17
theorem nodeP18 : checkTree kLarge ⟨314572800000,419430400000,0,104857600000⟩ nodeT18 = true := splitY_compose nodeP10 nodeP17
def subT19 : KDTree := .drop
theorem subP19 : checkTree kLarge ⟨314572800000,340787200000,104857600000,157286400000⟩ subT19 = true := by decide +kernel
def subT20 : KDTree := (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,65575,0,0,0,0,0,19819⟩,⟨1,1528,59402,0,0,0,0,1528,18173⟩])) (.splitX .drop (.arc [⟨0,0,66379,0,0,0,0,0,19172⟩,⟨1,1528,60107,0,0,0,0,1528,17581⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,67188,0,0,0,0,0,18525⟩,⟨1,1528,60816,0,0,0,0,1528,16989⟩])) (.splitX .drop (.arc [⟨0,0,68002,0,0,0,0,0,17879⟩,⟨1,1528,61528,0,0,0,0,1528,16398⟩])))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,68821,0,0,0,0,0,17234⟩,⟨1,1528,62244,0,0,0,0,1528,15807⟩])) (.splitX .drop (.arc [⟨0,0,69647,0,0,0,0,0,16590⟩,⟨1,1528,62963,0,0,0,0,1528,15217⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,70477,0,0,0,0,0,15946⟩,⟨1,1528,63687,0,0,0,0,1528,14627⟩])) (.splitX .drop (.arc [⟨0,0,71314,0,0,0,0,0,15303⟩,⟨1,1528,64414,0,0,0,0,1528,14038⟩]))))))) (.arc [⟨0,0,65575,0,0,0,0,0,15303⟩,⟨1,0,59402,0,0,0,0,0,14038⟩]))
theorem subP20 : checkTree kLarge ⟨340787200000,367001600000,104857600000,131072000000⟩ subT20 = true := by decide +kernel
def subT21 : KDTree := (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,72157,0,0,0,0,0,14661⟩,⟨1,1528,65145,0,0,0,0,1528,13450⟩])) (.splitX .drop (.arc [⟨0,0,73006,0,0,0,0,0,14019⟩,⟨1,1528,65880,0,0,0,0,1528,12861⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,73862,0,0,0,0,0,13378⟩,⟨1,1528,66620,0,0,0,0,1528,12274⟩])) (.splitX .drop (.arc [⟨0,0,74724,0,0,0,0,0,12737⟩,⟨1,1528,67363,0,0,0,0,1528,11687⟩])))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,75594,0,0,0,0,0,12097⟩,⟨1,1528,68112,0,0,0,0,1528,11100⟩])) (.splitX .drop (.arc [⟨0,0,76470,0,0,0,0,0,11457⟩,⟨1,1528,68864,0,0,0,0,1528,10513⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,77354,0,0,0,0,0,10818⟩,⟨1,1528,69622,0,0,0,0,1528,9927⟩])) (.splitX .drop (.arc [⟨0,0,78246,0,0,0,0,0,10180⟩,⟨1,1528,70384,0,0,0,0,1528,9341⟩]))))))) (.arc [⟨0,0,72157,0,0,0,0,0,10180⟩,⟨1,0,65145,0,0,0,0,0,9341⟩]))
theorem subP21 : checkTree kLarge ⟨340787200000,367001600000,131072000000,157286400000⟩ subT21 = true := by decide +kernel
def nodeT22 : KDTree := .splitY subT20 subT21
theorem nodeP22 : checkTree kLarge ⟨340787200000,367001600000,104857600000,157286400000⟩ nodeT22 = true := splitY_compose subP20 subP21
def nodeT23 : KDTree := .splitX subT19 nodeT22
theorem nodeP23 : checkTree kLarge ⟨314572800000,367001600000,104857600000,157286400000⟩ nodeT23 = true := splitX_compose subP19 nodeP22
def subT24 : KDTree := (.splitY (.arc [⟨0,0,65575,0,0,0,0,0,15303⟩,⟨1,0,59402,0,0,0,0,0,14038⟩]) (.arc [⟨0,0,72157,0,0,0,0,0,10180⟩,⟨1,0,65145,0,0,0,0,0,9341⟩]))
theorem subP24 : checkTree kLarge ⟨367001600000,419430400000,104857600000,157286400000⟩ subT24 = true := by decide +kernel
def nodeT25 : KDTree := .splitX nodeT23 subT24
theorem nodeP25 : checkTree kLarge ⟨314572800000,419430400000,104857600000,157286400000⟩ nodeT25 = true := splitX_compose nodeP23 subP24
def subT26 : KDTree := .drop
theorem subP26 : checkTree kLarge ⟨314572800000,340787200000,157286400000,209715200000⟩ subT26 = true := by decide +kernel
def subT27 : KDTree := (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,79146,0,0,0,0,0,9541⟩,⟨1,1528,71151,0,0,0,0,1528,8756⟩])) (.splitX .drop (.arc [⟨0,0,80054,0,0,0,0,0,8904⟩,⟨1,1528,71924,0,0,0,0,1528,8171⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨1,1528,72701,0,0,0,0,1528,7586⟩])) (.splitX .drop (.arc [⟨1,1528,73484,0,0,0,0,1528,7001⟩])))))) (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨1,1528,74273,0,0,0,0,1528,6417⟩])) (.splitX .drop (.arc [⟨1,1528,75068,0,0,0,0,1528,5833⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨1,1528,75868,0,0,0,0,1528,5249⟩])) (.splitX .drop (.arc [⟨1,1528,76674,0,0,0,0,1528,4665⟩]))))))) (.arc [⟨0,0,79146,0,0,0,0,0,5083⟩,⟨1,0,71151,0,0,0,0,0,4665⟩]))
theorem subP27 : checkTree kLarge ⟨340787200000,367001600000,157286400000,183500800000⟩ subT27 = true := by decide +kernel
def subT28 : KDTree := (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨1,1528,77487,0,0,0,0,1528,4082⟩])) (.splitX .drop (.arc [⟨1,1528,78306,0,0,0,0,1528,3498⟩])))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨1,1528,79132,0,0,0,0,1528,2915⟩])) (.splitX .drop (.arc [⟨1,1528,79965,0,0,0,0,1528,2332⟩])))))) (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,0,90690,0,0,0,0,0,1270⟩,⟨1,7789,80805,0,0,0,0,0,0⟩])) (.splitX .drop (.arc [⟨0,0,92780,0,0,0,0,0,0⟩,⟨1,7789,82508,0,0,0,0,0,0⟩]))))) (.arc [⟨1,0,77487,0,0,0,0,0,0⟩]))
theorem subP28 : checkTree kLarge ⟨340787200000,367001600000,183500800000,209715200000⟩ subT28 = true := by decide +kernel
def nodeT29 : KDTree := .splitY subT27 subT28
theorem nodeP29 : checkTree kLarge ⟨340787200000,367001600000,157286400000,209715200000⟩ nodeT29 = true := splitY_compose subP27 subP28
def nodeT30 : KDTree := .splitX subT26 nodeT29
theorem nodeP30 : checkTree kLarge ⟨314572800000,367001600000,157286400000,209715200000⟩ nodeT30 = true := splitX_compose subP26 nodeP29
def subT31 : KDTree := (.splitY (.arc [⟨0,0,79146,0,0,0,0,0,5083⟩,⟨1,0,71151,0,0,0,0,0,4665⟩]) (.arc [⟨1,0,77487,0,0,0,0,0,0⟩]))
theorem subP31 : checkTree kLarge ⟨367001600000,419430400000,157286400000,209715200000⟩ subT31 = true := by decide +kernel
def nodeT32 : KDTree := .splitX nodeT30 subT31
theorem nodeP32 : checkTree kLarge ⟨314572800000,419430400000,157286400000,209715200000⟩ nodeT32 = true := splitX_compose nodeP30 subP31
def nodeT33 : KDTree := .splitY nodeT25 nodeT32
theorem nodeP33 : checkTree kLarge ⟨314572800000,419430400000,104857600000,209715200000⟩ nodeT33 = true := splitY_compose nodeP25 nodeP32
def nodeT34 : KDTree := .splitY nodeT18 nodeT33
theorem nodeP34 : checkTree kLarge ⟨314572800000,419430400000,0,209715200000⟩ nodeT34 = true := splitY_compose nodeP18 nodeP33
def nodeT35 : KDTree := .splitX subT1 nodeT34
theorem nodeP35 : checkTree kLarge ⟨209715200000,419430400000,0,209715200000⟩ nodeT35 = true := splitX_compose subP1 nodeP34
def subT36 : KDTree := (.splitX .drop (.splitY (.splitX (.splitY (.splitX .drop (.splitY (.splitX (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,1271,94929,0,0,0,0,0,0⟩,⟨1,7789,84243,0,0,0,0,0,0⟩])) (.arc [⟨0,2541,97146,0,0,0,0,0,0⟩,⟨1,13323,86013,0,0,0,0,0,0⟩]))) (.splitX .drop (.arc [⟨0,5084,99436,0,0,0,0,0,0⟩,⟨1,13323,87819,0,0,0,0,0,0⟩]))) (.arc [⟨1,4666,84243,0,0,0,0,0,0⟩])) (.splitY (.splitX (.splitX .drop .drop) .drop) .drop))) (.splitX .drop .drop)) .drop) .drop))
theorem subP36 : checkTree kLarge ⟨209715200000,419430400000,209715200000,419430400000⟩ subT36 = true := by decide +kernel
def nodeT37 : KDTree := .splitY nodeT35 subT36
theorem nodeP37 : checkTree kLarge ⟨209715200000,419430400000,0,419430400000⟩ nodeT37 = true := splitY_compose nodeP35 subP36
def nodeT38 : KDTree := .splitX subT0 nodeT37
theorem nodeP38 : checkTree kLarge ⟨0,419430400000,0,419430400000⟩ nodeT38 = true := splitX_compose subP0 nodeP37
def subT39 : KDTree := (.splitX .drop .drop)
theorem subP39 : checkTree kLarge ⟨0,419430400000,419430400000,838860800000⟩ subT39 = true := by decide +kernel
def nodeT40 : KDTree := .splitY nodeT38 subT39
theorem nodeP40 : checkTree kLarge ⟨0,419430400000,0,838860800000⟩ nodeT40 = true := splitY_compose nodeP38 subP39
def subT41 : KDTree := (.splitY (.splitX (.splitY (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨0,0,41862,0,0,0,0,0,39098⟩,⟨1,0,38238,0,0,0,0,0,35737⟩]) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop)
theorem subP41 : checkTree kLarge ⟨419430400000,838860800000,0,838860800000⟩ subT41 = true := by decide +kernel
def nodeT42 : KDTree := .splitX nodeT40 subT41
theorem nodeP42 : checkTree kLarge ⟨0,838860800000,0,838860800000⟩ nodeT42 = true := splitX_compose nodeP40 subP41

theorem proved : ∀ x y : ℝ, RealDomain kLarge x y → (kLarge.target : ℝ) * (2 * Real.pi) ≤ weightedMeasure kLarge.sch x y :=
  cover_domain kLarge nodeT42 nodeP42

end ElevenPilot.Large
