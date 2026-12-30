module
public import RimRadius
public import RimMiddleData
@[expose] public section
namespace ElevenPilot.Pressure.Rim.Track
set_option maxHeartbeats 1800000000
set_option maxRecDepth 16384
set_option Elab.async false

private theorem join3 {w : Twelve.Three.Cell} {x y k : ℤ} {v : Bool} {a b : Tree}
    (c : admissible w x y=true)
    (l : verify chart3 Soft233.table.depth .three a (halfCell (narrow w x y) v false k)=true)
    (r : verify chart3 Soft233.table.depth .three b (halfCell (narrow w x y) v true k)=true) :
    verify chart3 Soft233.table.depth .three (.cut x y v k a b) w=true := by
  simp only [verify,c,l,r,Bool.and_self]

def part3_1 : Tree := (.cut 145704 136044 true (-80250) (.cut 129017 136044 false (94051) (.price 129017 129017 (-28377) (-28378))
  (.cut 129017 118112 true (-93625) (.cut 118476 118112 false (100951) (.price 118476 118112 (-27889) (-27890))
  (.cut 118476 111945 true (-100313) (.cut 112537 111945 false (104401) (.cut 112537 111945 true (-102357) (.cut 110622 111945 false (103379) (.price 110622 110622 (-27570) (-27571))
  (.price 110622 109647 (-31183) (-24466)))
  (.price 112537 111945 (-28037) (-28038)))
  (.cut 112537 108659 true (-103657) (.price 109379 108659 (-31633) (-25986))
  (.cut 112537 108659 false (106126) (.cut 112537 108659 true (-101985) (.price 110974 108659 (-31633) (-25226))
  (.cut 112537 108659 false (105263) (.price 112537 108659 (-28256) (-28257))
  (.price 112537 107815 (-32013) (-25226))))
  (.price 112537 106961 (-32393) (-25986)))))
  (.cut 118476 111945 false (104401) (.price 118476 111945 (-28696) (-28697))
  (.cut 118476 108659 true (-96969) (.cut 115567 108659 false (106126) (.price 115567 108659 (-28888) (-28889))
  (.cut 115567 106961 true (-98641) (.cut 114067 106961 false (106989) (.price 114067 106961 (-28980) (-28981))
  (.price 114067 106098 (-32773) (-25986)))
  (.price 115567 106961 (-29525) (-29526))))
  (.price 118476 108659 (-30006) (-30007))))))
  (.price 129017 118112 (-31403) (-31404))))
  (.price 145704 136044 (-36730) (-36731)))
private theorem test3_1 : verify chart3 Soft233.table.depth .three part3_1 ⟨70000,-107000,107852,-53500⟩=true := by decide +kernel

def part3_2_0_0 : Tree := (.cut 113959 105226 true (-101994) (.cut 110966 105226 true (-103610) (.price 109425 105226 (-33153) (-26679))
  (.price 110966 105226 (-33153) (-27357)))
  (.cut 113959 105226 false 110905 (.price 113959 105226 (-33153) (-27330))
  (.cut 113959 102059 true (-100378) (.price 112477 102059 (-34497) (-28022))
  (.price 113959 102059 (-34497) (-28675)))))
private theorem test3_2_0_0 : verify chart3 Soft233.table.depth .three part3_2_0_0 (halfCell (narrow (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true false (-92295)) 119601 105226) true false (-98761))=true := by decide +kernel
def part3_2_0_1 : Tree := (.cut 119601 105226 false 113726 (.cut 119601 105226 true (-95528) (.cut 116835 105226 false 110789 (.cut 116835 105226 true (-97145) (.price 115410 105226 (-33153) (-27279))
  (.cut 116835 105226 false 109320 (.price 116835 105226 (-30156) (-30157))
  (.price 116835 103718 (-33799) (-27279))))
  (.price 116835 102181 (-34446) (-28572)))
  (.cut 119601 105226 false 110789 (.cut 119601 105226 true (-93912) (.price 118231 105226 (-30819) (-30820))
  (.price 119601 105226 (-31225) (-31226)))
  (.cut 119601 102181 true (-93912) (.price 118231 102181 (-34446) (-28572))
  (.cut 119601 102181 false 112257 (.price 119601 102181 (-31497) (-31498))
  (.price 119601 100615 (-35093) (-28572))))))
  (.cut 119601 99017 true (-95528) (.cut 116835 99017 true (-97145) (.price 115410 99017 (-35739) (-29314))
  (.price 116835 99017 (-35739) (-29941)))
  (.cut 119601 99017 false 116663 (.price 119601 99017 (-35739) (-29866))
  (.cut 119601 95725 true (-93912) (.price 118231 95725 (-37033) (-30556))
  (.price 119601 95725 (-37033) (-31159))))))
private theorem test3_2_0_1 : verify chart3 Soft233.table.depth .three part3_2_0_1 (halfCell (narrow (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true false (-92295)) 119601 105226) true true (-98761))=true := by decide +kernel
def part3_2_0 : Tree := .cut 119601 105226 true (-98761) part3_2_0_0 part3_2_0_1
private theorem test3_2_0 : verify chart3 Soft233.table.depth .three part3_2_0 (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true false (-92295))=true := by
  unfold part3_2_0
  apply join3
  · decide +kernel
  · exact test3_2_0_0
  · exact test3_2_0_1
def part3_2_1_0 : Tree := (.cut 129659 105226 true (-85829) (.cut 124822 105226 false 113303 (.cut 124822 105226 true (-89062) (.cut 122261 105226 false 110577 (.price 122261 105226 (-31670) (-31671))
  (.cut 122261 102405 true (-90679) (.price 120943 102405 (-32094) (-32095))
  (.price 122261 102405 (-32504) (-32505))))
  (.price 124822 105226 (-33021) (-33022)))
  (.cut 124822 99480 true (-89062) (.cut 122261 99480 false 116029 (.cut 122261 99480 true (-90679) (.price 120943 99480 (-35553) (-29586))
  (.cut 122261 99480 false 114666 (.price 122261 99480 (-32752) (-32753))
  (.price 122261 97977 (-36153) (-29586))))
  (.price 122261 96447 (-36753) (-30787)))
  (.cut 124822 99480 false 116029 (.cut 124822 99480 true (-87446) (.price 123554 99480 (-33435) (-33436))
  (.price 124822 99480 (-33883) (-33884)))
  (.cut 124822 96447 true (-87446) (.price 123554 96447 (-36753) (-30787))
  (.cut 124822 96447 false 117392 (.price 124822 96447 (-34136) (-34137))
  (.price 124822 94887 (-37354) (-30787)))))))
  (.cut 129659 105226 false 113303 (.price 129659 105226 (-34149) (-34150))
  (.cut 129659 99480 true (-82596) (.cut 127287 99480 false 116029 (.price 127287 99480 (-34433) (-34434))
  (.cut 127287 96447 true (-84213) (.price 126066 96447 (-34833) (-34834))
  (.price 127287 96447 (-35349) (-35350))))
  (.price 129659 99480 (-35992) (-35993)))))
private theorem test3_2_1_0 : verify chart3 Soft233.table.depth .three part3_2_1_0 (halfCell (narrow (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true true (-92295)) 129659 105226) false false 118755)=true := by decide +kernel
def part3_2_1_1 : Tree := (.cut 129659 93297 true (-85829) (.cut 124822 93297 true (-89062) (.cut 122261 93297 false 120508 (.price 122261 93297 (-37954) (-31559))
  (.price 122261 91206 (-38726) (-32330)))
  (.price 124822 93297 (-37954) (-33458)))
  (.cut 129659 93297 false 124207 (.cut 129659 93297 true (-82596) (.cut 127287 93297 false 121481 (.cut 127287 93297 true (-84213) (.price 126066 93297 (-37954) (-31987))
  (.cut 127287 93297 false 120118 (.price 127287 93297 (-35605) (-35606))
  (.price 127287 91676 (-38554) (-31987))))
  (.price 127287 90023 (-39154) (-33187)))
  (.cut 129659 93297 false 121481 (.cut 129659 93297 true (-80980) (.price 128484 93297 (-36377) (-36378))
  (.price 129659 93297 (-36911) (-36912)))
  (.price 129659 90023 (-39154) (-33187))))
  (.cut 129659 86617 true (-82596) (.price 127287 86617 (-40354) (-34544))
  (.price 129659 86617 (-40354) (-35588)))))
private theorem test3_2_1_1 : verify chart3 Soft233.table.depth .three part3_2_1_1 (halfCell (narrow (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true true (-92295)) 129659 105226) false true 118755)=true := by decide +kernel
def part3_2_1 : Tree := .cut 129659 105226 false 118755 part3_2_1_0 part3_2_1_1
private theorem test3_2_1 : verify chart3 Soft233.table.depth .three part3_2_1 (halfCell (narrow ⟨107852,-105226,145704,-79363⟩ 129659 105226) true true (-92295))=true := by
  unfold part3_2_1
  apply join3
  · decide +kernel
  · exact test3_2_1_0
  · exact test3_2_1_1
def part3_2 : Tree := .cut 129659 105226 true (-92295) part3_2_0 part3_2_1
private theorem test3_2 : verify chart3 Soft233.table.depth .three part3_2 ⟨107852,-105226,145704,-79363⟩=true := by
  unfold part3_2
  apply join3
  · decide +kernel
  · exact test3_2_0
  · exact test3_2_1

def part3_3_0 : Tree := (.cut 145704 105226 true (-66432) (.cut 138297 105226 false 117315 (.price 138297 105226 (-37642) (-37643))
  (.cut 138297 94976 true (-72898) (.cut 134142 94976 false 122046 (.price 134142 94976 (-37975) (-37976))
  (.cut 134142 89328 true (-76131) (.cut 131943 89328 false 124412 (.price 131943 89328 (-38143) (-38144))
  (.price 131943 86355 (-40445) (-34319)))
  (.price 134142 89328 (-39692) (-39693))))
  (.price 138297 94976 (-41138) (-41139))))
  (.price 145704 105226 (-44203) (-44204)))
private theorem test3_3_0 : verify chart3 Soft233.table.depth .three part3_3_0 (halfCell (narrow ⟨107852,-79363,145704,-53500⟩ 145704 105226) false false 126778)=true := by decide +kernel
def part3_3_1_0 : Tree := (.cut 138297 83273 true (-72898) (.cut 134142 83273 false 130460 (.price 134142 83273 (-41486) (-35941))
  (.price 134142 78243 (-43108) (-37562)))
  (.cut 138297 83273 false 132537 (.cut 138297 83273 true (-69665) (.cut 136259 83273 false 129657 (.price 136259 83273 (-41354) (-41355))
  (.price 136259 79366 (-42754) (-36855)))
  (.price 138297 83273 (-42995) (-42996)))
  (.cut 138297 75269 true (-69665) (.price 136259 75269 (-44022) (-38494))
  (.cut 138297 75269 false 135417 (.price 138297 75269 (-44022) (-38123))
  (.price 138297 70966 (-45290) (-39391))))))
private theorem test3_3_1_0 : verify chart3 Soft233.table.depth .three part3_3_1_0 (halfCell (narrow (halfCell (narrow ⟨107852,-79363,145704,-53500⟩ 145704 105226) false true 126778) 145704 83273) true false (-66432))=true := by decide +kernel
def part3_3_1_1 : Tree := (.cut 145704 83273 false 136241 (.cut 145704 83273 true (-59966) (.cut 142145 83273 false 131509 (.price 142145 83273 (-44328) (-44329))
  (.cut 142145 76754 true (-63199) (.cut 140258 76754 false 133875 (.price 140258 76754 (-44400) (-44401))
  (.cut 140258 73297 true (-64816) (.price 139287 73297 (-44651) (-44652))
  (.price 140258 73297 (-45245) (-45246))))
  (.price 142145 76754 (-46165) (-46166))))
  (.price 145704 83273 (-48037) (-48038)))
  (.cut 145704 69693 true (-59966) (.cut 142145 69693 true (-63199) (.cut 140258 69693 false 138249 (.price 140258 69693 (-45653) (-39370))
  (.price 140258 66510 (-46537) (-40255)))
  (.cut 142145 69693 false 139193 (.price 142145 69693 (-46645) (-46646))
  (.cut 142145 64970 true (-61583) (.cut 141211 64970 false 140202 (.price 141211 64970 (-46640) (-46641))
  (.cut 141211 63293 true (-62391) (.price 140737 63293 (-46640) (-46641))
  (.price 141211 63293 (-47072) (-47073))))
  (.price 142145 64970 (-47653) (-47654)))))
  (.cut 145704 69693 false 140972 (.cut 145704 69693 true (-56733) (.price 143960 69693 (-48373) (-48374))
  (.price 145704 69693 (-49829) (-49830)))
  (.cut 145704 61990 true (-56733) (.cut 143960 61990 true (-58350) (.price 143061 61990 (-48512) (-48513))
  (.price 143960 61990 (-49349) (-49350)))
  (.price 145704 61990 (-50485) (-50486))))))
private theorem test3_3_1_1 : verify chart3 Soft233.table.depth .three part3_3_1_1 (halfCell (narrow (halfCell (narrow ⟨107852,-79363,145704,-53500⟩ 145704 105226) false true 126778) 145704 83273) true true (-66432))=true := by decide +kernel
def part3_3_1 : Tree := .cut 145704 83273 true (-66432) part3_3_1_0 part3_3_1_1
private theorem test3_3_1 : verify chart3 Soft233.table.depth .three part3_3_1 (halfCell (narrow ⟨107852,-79363,145704,-53500⟩ 145704 105226) false true 126778)=true := by
  unfold part3_3_1
  apply join3
  · decide +kernel
  · exact test3_3_1_0
  · exact test3_3_1_1
def part3_3 : Tree := .cut 145704 105226 false 126778 part3_3_0 part3_3_1
private theorem test3_3 : verify chart3 Soft233.table.depth .three part3_3 ⟨107852,-79363,145704,-53500⟩=true := by
  unfold part3_3
  apply join3
  · decide +kernel
  · exact test3_3_0
  · exact test3_3_1

def part3_4 : Tree := .cut 145704 105226 true (-79363) part3_2 part3_3
private theorem test3_4 : verify chart3 Soft233.table.depth .three part3_4 ⟨107852,-107000,145704,-53500⟩=true := by
  unfold part3_4
  apply join3
  · decide +kernel
  · exact test3_2
  · exact test3_3

def part3_5 : Tree := .cut 145704 136044 false (107852) part3_1 part3_4
private theorem test3_5 : verify chart3 Soft233.table.depth .three part3_5 ⟨70000,-107000,165667,-53500⟩=true := by
  unfold part3_5
  apply join3
  · decide +kernel
  · exact test3_1
  · exact test3_4

def part3_6_0 : Tree := (.cut 165667 136044 true (-26750) (.price 157658 136044 (-52187) (-52188))
  (.price 165667 136044 (-69803) (-69804)))
private theorem test3_6_0 : verify chart3 Soft233.table.depth .three part3_6_0 (halfCell (narrow ⟨70000,-53500,165667,0⟩ 165667 136044) false false 117833)=true := by decide +kernel
def part3_6_1_0 : Tree := (.cut 157658 94376 false 137745 (.cut 157658 94376 true (-40125) (.price 152212 94376 (-52298) (-52299))
  (.price 157658 94376 (-59039) (-59040)))
  (.cut 157658 67320 true (-40125) (.cut 152212 67320 false 144978 (.cut 152212 67320 true (-46813) (.price 149097 67320 (-52274) (-52275))
  (.price 152212 67320 (-55311) (-55312)))
  (.cut 152212 54861 true (-46813) (.cut 149097 54861 true (-50157) (.price 147436 54861 (-52149) (-52150))
  (.price 149097 54861 (-53797) (-53798)))
  (.cut 152212 54861 false 148595 (.price 152212 54861 (-55692) (-55693))
  (.cut 152212 47838 true (-43469) (.price 150688 47838 (-55426) (-55427))
  (.price 152212 47838 (-57029) (-57030))))))
  (.cut 157658 67320 false 147701 (.price 157658 67320 (-59760) (-59761))
  (.cut 157658 49632 true (-33438) (.price 155062 49632 (-59237) (-59238))
  (.price 157658 49632 (-62324) (-62325))))))
private theorem test3_6_1_0 : verify chart3 Soft233.table.depth .three part3_6_1_0 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,165667,0⟩ 165667 136044) false true 117833) 165667 94376) true false (-26750))=true := by decide +kernel
def part3_6_1_1 : Tree := (.cut 165667 94376 false 141750 (.price 165667 94376 (-69259) (-69260))
  (.cut 165667 60653 true (-13375) (.cut 162122 60653 false 151936 (.price 162122 60653 (-66304) (-66305))
  (.cut 162122 40741 true (-20063) (.price 160008 40741 (-65329) (-65330))
  (.price 162122 40741 (-68243) (-68244))))
  (.cut 165667 60653 false 153708 (.price 165667 60653 (-72606) (-72607))
  (.cut 165667 36690 true (-6688) (.cut 164006 36690 false 158857 (.price 164006 36690 (-71103) (-71104))
  (.cut 164006 23423 true (-10032) (.price 163093 23423 (-70361) (-70362))
  (.price 164006 23423 (-71705) (-71706))))
  (.cut 165667 36690 false 159687 (.price 165667 36690 (-73962) (-73963))
  (.cut 165667 21018 true (-3344) (.price 164864 21018 (-73049) (-73050))
  (.price 165667 21018 (-74350) (-74351))))))))
private theorem test3_6_1_1 : verify chart3 Soft233.table.depth .three part3_6_1_1 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,165667,0⟩ 165667 136044) false true 117833) 165667 94376) true true (-26750))=true := by decide +kernel
def part3_6_1 : Tree := .cut 165667 94376 true (-26750) part3_6_1_0 part3_6_1_1
private theorem test3_6_1 : verify chart3 Soft233.table.depth .three part3_6_1 (halfCell (narrow ⟨70000,-53500,165667,0⟩ 165667 136044) false true 117833)=true := by
  unfold part3_6_1
  apply join3
  · decide +kernel
  · exact test3_6_1_0
  · exact test3_6_1_1
def part3_6 : Tree := .cut 165667 136044 false 117833 part3_6_0 part3_6_1
private theorem test3_6 : verify chart3 Soft233.table.depth .three part3_6 ⟨70000,-53500,165667,0⟩=true := by
  unfold part3_6
  apply join3
  · decide +kernel
  · exact test3_6_0
  · exact test3_6_1

def part3_7 : Tree := .cut 165667 136044 true (-53500) part3_5 part3_6
private theorem test3_7 : verify chart3 Soft233.table.depth .three part3_7 ⟨70000,-107000,165667,0⟩=true := by
  unfold part3_7
  apply join3
  · decide +kernel
  · exact test3_5
  · exact test3_6

def part3_8 : Tree := (.cut 165667 136044 true (26750) (.price 165667 136044 (-87307) (-87308))
  (.price 157658 136044 (-101824) (-101825)))
private theorem test3_8 : verify chart3 Soft233.table.depth .three part3_8 ⟨70000,0,117833,53500⟩=true := by decide +kernel

def part3_9_0 : Tree := (.cut 165667 94376 true 13375 (.price 165667 94376 (-79803) (-79804))
  (.price 162122 94376 (-86611) (-86612)))
private theorem test3_9_0 : verify chart3 Soft233.table.depth .three part3_9_0 (halfCell (narrow ⟨117833,0,165667,26750⟩ 165667 94376) false false 141750)=true := by decide +kernel
def part3_9_1 : Tree := (.cut 165667 60653 true 13375 (.cut 165667 60653 false 153708 (.price 165667 60653 (-78891) (-78892))
  (.cut 165667 36690 true 6687 (.cut 165667 36690 false 159687 (.price 165667 36690 (-76810) (-76811))
  (.cut 165667 21018 true 3343 (.cut 165667 21018 false 162677 (.price 165667 21018 (-75882) (-75883))
  (.cut 165667 11487 true 1671 (.price 165667 11487 (-75335) (-75336))
  (.price 165273 11487 (-76023) (-76024))))
  (.price 164865 21018 (-77094) (-77095))))
  (.cut 164007 36690 false 158857 (.price 164007 36690 (-79732) (-79733))
  (.cut 164007 23423 true 10031 (.price 164007 23423 (-78503) (-78504))
  (.price 163093 23423 (-79923) (-79924))))))
  (.cut 162122 60653 false 151936 (.cut 162122 60653 true 20062 (.price 162122 60653 (-83356) (-83357))
  (.price 160009 60653 (-86306) (-86307)))
  (.cut 162122 40741 true 20062 (.cut 162122 40741 false 157029 (.price 162122 40741 (-82754) (-82755))
  (.cut 162122 28429 true 16718 (.price 162122 28429 (-81377) (-81378))
  (.price 161095 28429 (-82843) (-82844))))
  (.cut 160009 40741 false 155972 (.price 160009 40741 (-85716) (-85717))
  (.cut 160009 31165 true 23406 (.price 160009 31165 (-84330) (-84331))
  (.price 158863 31165 (-85832) (-85833)))))))
private theorem test3_9_1 : verify chart3 Soft233.table.depth .three part3_9_1 (halfCell (narrow ⟨117833,0,165667,26750⟩ 165667 94376) false true 141750)=true := by decide +kernel
def part3_9 : Tree := .cut 165667 94376 false 141750 part3_9_0 part3_9_1
private theorem test3_9 : verify chart3 Soft233.table.depth .three part3_9 ⟨117833,0,165667,26750⟩=true := by
  unfold part3_9
  apply join3
  · decide +kernel
  · exact test3_9_0
  · exact test3_9_1

def part3_10_0 : Tree := (.cut 157658 94376 true 40125 (.price 157658 94376 (-93941) (-93942))
  (.cut 152212 94376 false 127789 (.price 152212 94376 (-101416) (-101417))
  (.cut 152212 81921 true 46812 (.price 152212 81921 (-97560) (-97561))
  (.price 149097 81921 (-99947) (-99948)))))
private theorem test3_10_0 : verify chart3 Soft233.table.depth .three part3_10_0 (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false false 137745)=true := by decide +kernel
def part3_10_1_0_0 : Tree := (.cut 157658 67320 true 33437 (.price 157658 67320 (-89928) (-89929))
  (.price 155062 67320 (-92834) (-92835)))
private theorem test3_10_1_0_0 : verify chart3 Soft233.table.depth .three part3_10_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false false 147701)=true := by decide +kernel
def part3_10_1_0_1_0 : Tree := (.cut 157658 49632 false 152679 (.price 157658 49632 (-89064) (-89065))
  (.cut 157658 39070 true 30093 (.cut 157658 39070 false 155168 (.price 157658 39070 (-87734) (-87735))
  (.cut 157658 33176 true 28421 (.price 157658 33176 (-86926) (-86927))
  (.price 157032 33176 (-87695) (-87696))))
  (.cut 156391 39070 false 154535 (.price 156391 39070 (-89223) (-89224))
  (.cut 156391 34721 true 31765 (.price 156391 34721 (-88479) (-88480))
  (.price 155735 34721 (-89261) (-89262))))))
private theorem test3_10_1_0_1_0 : verify chart3 Soft233.table.depth .three part3_10_1_0_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false true 147701) 157658 49632) true false 33437)=true := by decide +kernel
def part3_10_1_0_1_1_0 : Tree := (.cut 155062 49632 true 36781 (.price 155062 49632 (-91160) (-91161))
  (.cut 153670 49632 false 149541 (.price 153670 49632 (-92904) (-92905))
  (.cut 153670 45893 true 38453 (.price 153670 45893 (-92072) (-92073))
  (.cut 152949 45893 false 150461 (.price 152949 45893 (-92936) (-92937))
  (.cut 152949 43955 true 39289 (.price 152949 43955 (-92520) (-92521))
  (.price 152583 43955 (-92862) (-92863)))))))
private theorem test3_10_1_0_1_1_0 : verify chart3 Soft233.table.depth .three part3_10_1_0_1_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false true 147701) 157658 49632) true true 33437) 155062 49632) false false 151381)=true := by decide +kernel
def part3_10_1_0_1_1_1 : Tree := (.cut 155062 41967 true 36781 (.cut 155062 41967 false 153221 (.cut 155062 41967 true 35109 (.price 155062 41967 (-90360) (-90361))
  (.price 154374 41967 (-91043) (-91044)))
  (.cut 155062 37826 true 35109 (.cut 155062 37826 false 154141 (.price 155062 37826 (-90206) (-90207))
  (.cut 155062 35666 true 34273 (.price 155062 35666 (-89825) (-89826))
  (.price 154720 35666 (-90221) (-90222))))
  (.cut 154374 37826 true 35945 (.price 154374 37826 (-90622) (-90623))
  (.price 154024 37826 (-91022) (-91023)))))
  (.cut 153670 41967 true 38453 (.cut 153670 41967 false 152525 (.cut 153670 41967 true 37617 (.price 153670 41967 (-91630) (-91631))
  (.price 153311 41967 (-91976) (-91977)))
  (.cut 153670 39419 true 37617 (.price 153670 39419 (-91437) (-91438))
  (.price 153311 39419 (-94387) (-90112))))
  (.cut 152949 41967 true 39289 (.cut 152949 41967 false 152165 (.price 152949 41967 (-92386) (-92387))
  (.price 152949 40230 (-94755) (-90112)))
  (.price 152583 41967 (-95123) (-90112)))))
private theorem test3_10_1_0_1_1_1 : verify chart3 Soft233.table.depth .three part3_10_1_0_1_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false true 147701) 157658 49632) true true 33437) 155062 49632) false true 151381)=true := by decide +kernel
def part3_10_1_0_1_1 : Tree := .cut 155062 49632 false 151381 part3_10_1_0_1_1_0 part3_10_1_0_1_1_1
private theorem test3_10_1_0_1_1 : verify chart3 Soft233.table.depth .three part3_10_1_0_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false true 147701) 157658 49632) true true 33437)=true := by
  unfold part3_10_1_0_1_1
  apply join3
  · decide +kernel
  · exact test3_10_1_0_1_1_0
  · exact test3_10_1_0_1_1_1
def part3_10_1_0_1 : Tree := .cut 157658 49632 true 33437 part3_10_1_0_1_0 part3_10_1_0_1_1
private theorem test3_10_1_0_1 : verify chart3 Soft233.table.depth .three part3_10_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125) 157658 67320) false true 147701)=true := by
  unfold part3_10_1_0_1
  apply join3
  · decide +kernel
  · exact test3_10_1_0_1_0
  · exact test3_10_1_0_1_1
def part3_10_1_0 : Tree := .cut 157658 67320 false 147701 part3_10_1_0_0 part3_10_1_0_1
private theorem test3_10_1_0 : verify chart3 Soft233.table.depth .three part3_10_1_0 (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true false 40125)=true := by
  unfold part3_10_1_0
  apply join3
  · decide +kernel
  · exact test3_10_1_0_0
  · exact test3_10_1_0_1
def part3_10_1_1_0 : Tree := (.cut 152212 67320 true 46812 (.cut 152212 67320 false 141361 (.price 152212 67320 (-96792) (-96793))
  (.cut 152212 61324 true 43468 (.price 152212 61324 (-95155) (-95156))
  (.cut 150689 61324 false 143169 (.price 150689 61324 (-96802) (-96803))
  (.cut 150689 58157 true 45140 (.price 150689 58157 (-95988) (-95989))
  (.price 149902 58157 (-96626) (-96627))))))
  (.cut 149097 67320 false 141361 (.cut 149097 67320 true 50156 (.price 149097 67320 (-98384) (-98385))
  (.cut 147436 67320 false 139553 (.price 147436 67320 (-99908) (-99909))
  (.cut 147436 64376 true 51828 (.price 147436 64376 (-99165) (-99166))
  (.price 146579 64376 (-100644) (-94214)))))
  (.cut 149097 61324 true 50156 (.cut 149097 61324 false 143169 (.cut 149097 61324 true 48484 (.price 149097 61324 (-97590) (-97591))
  (.price 148275 61324 (-98192) (-98193)))
  (.cut 149097 58157 true 48484 (.cut 149097 58157 false 144073 (.price 149097 58157 (-97414) (-97415))
  (.price 149097 56526 (-98436) (-92005)))
  (.price 148275 58157 (-99172) (-92741))))
  (.price 147436 61324 (-99908) (-94214)))))
private theorem test3_10_1_1_0 : verify chart3 Soft233.table.depth .three part3_10_1_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true true 40125) 152212 67320) false false 144978)=true := by decide +kernel
def part3_10_1_1_1 : Tree := (.cut 152212 54861 true 46812 (.cut 152212 54861 false 148595 (.cut 152212 54861 true 43468 (.cut 152212 54861 false 146786 (.price 152212 54861 (-94799) (-94800))
  (.cut 152212 51427 true 41796 (.price 152212 51427 (-93981) (-93982))
  (.cut 151459 51427 false 147690 (.price 151459 51427 (-94815) (-94816))
  (.cut 151459 49654 true 42632 (.price 151459 49654 (-94402) (-94403))
  (.price 151076 49654 (-94739) (-94740))))))
  (.cut 150689 54861 false 146786 (.cut 150689 54861 true 45140 (.price 150689 54861 (-95630) (-95631))
  (.price 149902 54861 (-97700) (-91269)))
  (.price 150689 51427 (-96963) (-91269))))
  (.cut 152212 47838 true 43468 (.cut 152212 47838 false 150403 (.cut 152212 47838 true 41796 (.cut 152212 47838 false 149499 (.price 152212 47838 (-93805) (-93806))
  (.cut 152212 45981 true 40960 (.price 152212 45981 (-93390) (-93391))
  (.price 151838 45981 (-95859) (-90112))))
  (.price 151459 47838 (-96227) (-90112)))
  (.price 152212 44079 (-95491) (-90112)))
  (.price 150689 47838 (-96963) (-91269))))
  (.cut 149097 54861 true 50156 (.price 149097 54861 (-98436) (-92741))
  (.price 147436 54861 (-99908) (-94214))))
private theorem test3_10_1_1_1 : verify chart3 Soft233.table.depth .three part3_10_1_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true true 40125) 152212 67320) false true 144978)=true := by decide +kernel
def part3_10_1_1 : Tree := .cut 152212 67320 false 144978 part3_10_1_1_0 part3_10_1_1_1
private theorem test3_10_1_1 : verify chart3 Soft233.table.depth .three part3_10_1_1 (halfCell (narrow (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745) 157658 67320) true true 40125)=true := by
  unfold part3_10_1_1
  apply join3
  · decide +kernel
  · exact test3_10_1_1_0
  · exact test3_10_1_1_1
def part3_10_1 : Tree := .cut 157658 67320 true 40125 part3_10_1_0 part3_10_1_1
private theorem test3_10_1 : verify chart3 Soft233.table.depth .three part3_10_1 (halfCell (narrow ⟨117833,26750,165667,53500⟩ 157658 94376) false true 137745)=true := by
  unfold part3_10_1
  apply join3
  · decide +kernel
  · exact test3_10_1_0
  · exact test3_10_1_1
def part3_10 : Tree := .cut 157658 94376 false 137745 part3_10_0 part3_10_1
private theorem test3_10 : verify chart3 Soft233.table.depth .three part3_10 ⟨117833,26750,165667,53500⟩=true := by
  unfold part3_10
  apply join3
  · decide +kernel
  · exact test3_10_0
  · exact test3_10_1

def part3_11 : Tree := .cut 165667 94376 true (26750) part3_9 part3_10
private theorem test3_11 : verify chart3 Soft233.table.depth .three part3_11 ⟨117833,0,165667,53500⟩=true := by
  unfold part3_11
  apply join3
  · decide +kernel
  · exact test3_9
  · exact test3_10

def part3_12 : Tree := .cut 165667 136044 false (117833) part3_8 part3_11
private theorem test3_12 : verify chart3 Soft233.table.depth .three part3_12 ⟨70000,0,165667,53500⟩=true := by
  unfold part3_12
  apply join3
  · decide +kernel
  · exact test3_8
  · exact test3_11

def part3_13 : Tree := (.cut 145704 136044 true (80250) (.price 145704 136044 (-113818) (-113819))
  (.cut 129017 136044 false (94051) (.price 129017 129017 (-120537) (-120538))
  (.cut 129017 118112 true (93625) (.price 129017 118112 (-116883) (-116884))
  (.cut 118476 118112 false (100951) (.price 118476 118112 (-120027) (-120028))
  (.cut 118476 111945 true (100312) (.cut 118476 111945 false (104401) (.price 118476 111945 (-118972) (-118973))
  (.cut 118476 108659 true (96968) (.price 118476 108659 (-117576) (-117577))
  (.cut 115568 108659 false (106126) (.price 115568 108659 (-118543) (-118544))
  (.cut 115568 106961 true (98640) (.price 115568 106961 (-117833) (-117834))
  (.cut 114068 106961 false (106989) (.price 114068 106961 (-118319) (-118320))
  (.price 114068 106098 (-121257) (-114826)))))))
  (.cut 112538 111945 false (104401) (.cut 112538 111945 true (102356) (.price 112538 111945 (-119379) (-119380))
  (.cut 110623 111945 false (103378) (.price 110623 110623 (-119730) (-119731))
  (.price 110623 109648 (-122893) (-116626))))
  (.cut 112538 108659 true (103656) (.cut 112538 108659 false (106126) (.cut 112538 108659 true (101984) (.cut 112538 108659 false (105263) (.price 112538 108659 (-119025) (-119026))
  (.price 112538 107815 (-121993) (-115562)))
  (.price 110975 108659 (-122729) (-116298)))
  (.price 112538 106961 (-121993) (-116298)))
  (.price 109380 108659 (-123465) (-117771)))))))))
private theorem test3_13 : verify chart3 Soft233.table.depth .three part3_13 ⟨70000,53500,107852,107000⟩=true := by decide +kernel

def part3_14_0 : Tree := (.cut 145704 105226 true 66431 (.price 145704 105226 (-105808) (-105809))
  (.cut 138298 105226 false 117315 (.price 138298 105226 (-111271) (-111272))
  (.cut 138298 94976 true 72897 (.cut 138298 94976 false 122046 (.price 138298 94976 (-109051) (-109052))
  (.cut 138298 89328 true 69664 (.price 138298 89328 (-107431) (-107432))
  (.price 136260 89328 (-108272) (-108273))))
  (.cut 134143 94976 false 122046 (.price 134143 94976 (-110597) (-110598))
  (.cut 134143 89328 true 76130 (.cut 134143 89328 false 124412 (.price 134143 89328 (-109546) (-109547))
  (.cut 134143 86355 true 74513 (.price 134143 86355 (-108773) (-108774))
  (.price 133054 86355 (-110633) (-104178))))
  (.cut 131944 89328 false 124412 (.cut 131944 89328 true 77746 (.price 131944 89328 (-110014) (-110015))
  (.cut 130813 89328 false 123229 (.price 130813 89328 (-110615) (-110616))
  (.price 130813 87855 (-112057) (-105602))))
  (.price 131944 86355 (-111345) (-105602))))))))
private theorem test3_14_0 : verify chart3 Soft233.table.depth .three part3_14_0 (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false false 126778)=true := by decide +kernel
def part3_14_1_0_0 : Tree := (.cut 145704 83273 true 59965 (.cut 145704 83273 false 131509 (.price 145704 83273 (-103427) (-103428))
  (.cut 145704 76754 true 56732 (.price 145704 76754 (-101667) (-101668))
  (.cut 143960 76754 false 133875 (.price 143960 76754 (-103214) (-103215))
  (.cut 143960 73297 true 58348 (.price 143960 73297 (-102330) (-102331))
  (.price 143062 73297 (-102867) (-102868))))))
  (.cut 142146 83273 false 131509 (.cut 142146 83273 true 63198 (.price 142146 83273 (-104663) (-104664))
  (.price 140259 83273 (-105574) (-105575)))
  (.cut 142146 76754 true 63198 (.cut 142146 76754 false 133875 (.cut 142146 76754 true 61581 (.price 142146 76754 (-103845) (-103846))
  (.price 141212 76754 (-104311) (-104312)))
  (.cut 142146 73297 true 61581 (.price 142146 73297 (-104227) (-97772))
  (.price 141212 73297 (-104939) (-98484))))
  (.price 140259 76754 (-105651) (-99907)))))
private theorem test3_14_1_0_0 : verify chart3 Soft233.table.depth .three part3_14_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false true 126778) 145704 83273) true false 66431) 145704 83273) false false 136241)=true := by decide +kernel
def part3_14_1_0_1 : Tree := (.cut 145704 69693 true 59965 (.cut 145704 69693 false 140972 (.cut 145704 69693 true 56732 (.cut 145704 69693 false 138606 (.cut 145704 69693 true 55116 (.price 145704 69693 (-100812) (-100813))
  (.price 144841 69693 (-102092) (-95637)))
  (.price 145704 65931 (-101381) (-95637)))
  (.cut 143960 69693 false 138606 (.cut 143960 69693 true 58348 (.price 143960 69693 (-102804) (-96348))
  (.price 143062 69693 (-103515) (-97060)))
  (.cut 143960 65931 true 58348 (.price 143960 65931 (-102804) (-96348))
  (.price 143062 65931 (-103515) (-97060)))))
  (.cut 145704 61990 true 56732 (.price 145704 61990 (-101381) (-95637))
  (.cut 143960 61990 true 58348 (.price 143960 61990 (-102804) (-96348))
  (.price 143062 61990 (-103515) (-97060)))))
  (.cut 142146 69693 true 63198 (.cut 142146 69693 false 139193 (.cut 142146 69693 true 61581 (.price 142146 69693 (-104227) (-97772))
  (.price 141212 69693 (-104939) (-98484)))
  (.cut 142146 64970 true 61581 (.price 142146 64970 (-104227) (-97772))
  (.price 141212 64970 (-104939) (-98484))))
  (.price 140259 69693 (-105651) (-99907))))
private theorem test3_14_1_0_1 : verify chart3 Soft233.table.depth .three part3_14_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false true 126778) 145704 83273) true false 66431) 145704 83273) false true 136241)=true := by decide +kernel
def part3_14_1_0 : Tree := .cut 145704 83273 false 136241 part3_14_1_0_0 part3_14_1_0_1
private theorem test3_14_1_0 : verify chart3 Soft233.table.depth .three part3_14_1_0 (halfCell (narrow (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false true 126778) 145704 83273) true false 66431)=true := by
  unfold part3_14_1_0
  apply join3
  · decide +kernel
  · exact test3_14_1_0_0
  · exact test3_14_1_0_1
def part3_14_1_1 : Tree := (.cut 138298 83273 true 72897 (.cut 138298 83273 false 132538 (.cut 138298 83273 true 69664 (.cut 138298 83273 false 129658 (.cut 138298 83273 true 68047 (.price 138298 83273 (-106530) (-106531))
  (.price 137289 83273 (-106963) (-106964)))
  (.price 138298 79365 (-107074) (-101331)))
  (.cut 136260 83273 false 129658 (.cut 136260 83273 true 71280 (.cut 136260 83273 false 128218 (.price 136260 83273 (-107673) (-107674))
  (.price 136260 81341 (-108498) (-102043)))
  (.price 135212 83273 (-109210) (-102755)))
  (.price 136260 79365 (-108498) (-102755))))
  (.cut 138298 75268 true 69664 (.price 138298 75268 (-107074) (-101331))
  (.price 136260 75268 (-108498) (-102755))))
  (.cut 134143 83273 false 130460 (.cut 134143 83273 true 76130 (.price 134143 83273 (-109922) (-104178))
  (.price 131944 83273 (-111345) (-105602)))
  (.cut 134143 78243 true 75570 (.price 134143 78243 (-109922) (-103931))
  (.price 132331 78243 (-111098) (-105108)))))
private theorem test3_14_1_1 : verify chart3 Soft233.table.depth .three part3_14_1_1 (halfCell (narrow (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false true 126778) 145704 83273) true true 66431)=true := by decide +kernel
def part3_14_1 : Tree := .cut 145704 83273 true 66431 part3_14_1_0 part3_14_1_1
private theorem test3_14_1 : verify chart3 Soft233.table.depth .three part3_14_1 (halfCell (narrow ⟨107852,53500,145704,79363⟩ 145704 105226) false true 126778)=true := by
  unfold part3_14_1
  apply join3
  · decide +kernel
  · exact test3_14_1_0
  · exact test3_14_1_1
def part3_14 : Tree := .cut 145704 105226 false 126778 part3_14_0 part3_14_1
private theorem test3_14 : verify chart3 Soft233.table.depth .three part3_14 ⟨107852,53500,145704,79363⟩=true := by
  unfold part3_14
  apply join3
  · decide +kernel
  · exact test3_14_0
  · exact test3_14_1

def part3_15_0 : Tree := (.cut 129659 105226 false 118755 (.cut 129659 105226 true 85828 (.cut 129659 105226 false 113303 (.price 129659 105226 (-113947) (-113948))
  (.price 129659 99480 (-112777) (-112778)))
  (.cut 124823 105226 false 113303 (.price 124823 105226 (-115366) (-115367))
  (.cut 124823 99480 true 89061 (.cut 124823 99480 false 116029 (.price 124823 99480 (-114165) (-114166))
  (.cut 124823 96447 true 87444 (.price 124823 96447 (-113306) (-113307))
  (.price 123555 96447 (-116327) (-109872))))
  (.cut 122262 99480 false 116029 (.cut 122262 99480 true 90677 (.price 122262 99480 (-114542) (-114543))
  (.price 120945 99480 (-117750) (-111295)))
  (.price 122262 96447 (-117039) (-111295))))))
  (.cut 129659 93297 true 85828 (.cut 129659 93297 false 124207 (.cut 129659 93297 true 82595 (.cut 129659 93297 false 121481 (.price 129659 93297 (-111637) (-111638))
  (.price 129659 90023 (-112769) (-107025)))
  (.cut 127287 93297 false 121481 (.cut 127287 93297 true 84211 (.cut 127287 93297 false 120118 (.price 127287 93297 (-112330) (-112331))
  (.price 127287 91676 (-114192) (-107736)))
  (.price 126067 93297 (-114903) (-108448)))
  (.price 127287 90023 (-114192) (-108448))))
  (.price 129659 86617 (-112769) (-108448)))
  (.cut 124823 93297 true 89061 (.price 124823 93297 (-115615) (-109872))
  (.price 122262 93297 (-117039) (-111295)))))
private theorem test3_15_0 : verify chart3 Soft233.table.depth .three part3_15_0 (halfCell (narrow ⟨107852,79363,145704,105226⟩ 129659 105226) true false 92294)=true := by decide +kernel
def part3_15_1 : Tree := (.cut 119601 105226 true 98760 (.cut 119601 105226 false 113726 (.cut 119601 105226 true 95527 (.cut 119601 105226 false 110789 (.price 119601 105226 (-116622) (-116623))
  (.cut 119601 102181 true 93910 (.cut 119601 102181 false 112257 (.price 119601 102181 (-115969) (-115970))
  (.price 119601 100615 (-118462) (-112007)))
  (.price 118232 102181 (-119174) (-112719))))
  (.cut 116836 105226 false 110789 (.cut 116836 105226 true 97143 (.cut 116836 105226 false 109320 (.price 116836 105226 (-117221) (-117222))
  (.price 116836 103718 (-119886) (-113431)))
  (.price 115412 105226 (-120598) (-114143)))
  (.price 116836 102181 (-119886) (-114143))))
  (.cut 119601 99017 true 95527 (.price 119601 99017 (-118462) (-112719))
  (.price 116836 99017 (-119886) (-114143))))
  (.cut 113959 105226 true 101993 (.cut 113959 105226 false 110905 (.price 113959 105226 (-121310) (-115566))
  (.cut 113959 102059 true 100376 (.price 113959 102059 (-121310) (-114854))
  (.price 112479 102059 (-122021) (-115566))))
  (.cut 110967 105226 true 103609 (.price 110967 105226 (-122733) (-116278))
  (.price 109426 105226 (-123445) (-116990)))))
private theorem test3_15_1 : verify chart3 Soft233.table.depth .three part3_15_1 (halfCell (narrow ⟨107852,79363,145704,105226⟩ 129659 105226) true true 92294)=true := by decide +kernel
def part3_15 : Tree := .cut 129659 105226 true 92294 part3_15_0 part3_15_1
private theorem test3_15 : verify chart3 Soft233.table.depth .three part3_15 ⟨107852,79363,145704,105226⟩=true := by
  unfold part3_15
  apply join3
  · decide +kernel
  · exact test3_15_0
  · exact test3_15_1

def part3_16 : Tree := .cut 145704 105226 true (79363) part3_14 part3_15
private theorem test3_16 : verify chart3 Soft233.table.depth .three part3_16 ⟨107852,53500,145704,107000⟩=true := by
  unfold part3_16
  apply join3
  · decide +kernel
  · exact test3_14
  · exact test3_15

def part3_17 : Tree := .cut 145704 136044 false (107852) part3_13 part3_16
private theorem test3_17 : verify chart3 Soft233.table.depth .three part3_17 ⟨70000,53500,165667,107000⟩=true := by
  unfold part3_17
  apply join3
  · decide +kernel
  · exact test3_13
  · exact test3_16

def part3_18 : Tree := .cut 165667 136044 true (53500) part3_12 part3_17
private theorem test3_18 : verify chart3 Soft233.table.depth .three part3_18 ⟨70000,0,165667,107000⟩=true := by
  unfold part3_18
  apply join3
  · decide +kernel
  · exact test3_12
  · exact test3_17

def plan3 : Tree := .cut 165667 136044 true (0) part3_7 part3_18
theorem run3 : verify chart3 Soft233.table.depth .three plan3 start=true := by
  unfold plan3
  apply join3
  · decide +kernel
  · exact test3_7
  · exact test3_18

theorem radial3 : attached true plan3 start=true := by decide +kernel

end ElevenPilot.Pressure.Rim.Track
