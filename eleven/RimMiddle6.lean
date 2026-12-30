module
public import RimMiddleBox
public import RimMiddleData
@[expose] public section
namespace ElevenPilot.Pressure.Rim.Track
set_option maxHeartbeats 1800000000
set_option maxRecDepth 16384
set_option Elab.async false

private theorem join6 {w : Twelve.Three.Cell} {x y k : ℤ} {v : Bool} {a b : Tree}
    (c : admissible w x y=true)
    (l : verify chart6 Soft233.table.depth .six a (halfCell (narrow w x y) v false k)=true)
    (r : verify chart6 Soft233.table.depth .six b (halfCell (narrow w x y) v true k)=true) :
    verify chart6 Soft233.table.depth .six (.cut x y v k a b) w=true := by
  simp only [verify,c,l,r,Bool.and_self]

def part6_1 : Tree := (.cut 145704 136044 true (-80250) (.cut 129017 136044 false (94051) (.price 129017 129017 (103596) (103595))
  (.cut 129017 118112 true (-93625) (.price 118476 118112 (105499) (105498))
  (.price 129017 118112 (100840) (100839))))
  (.cut 145704 136044 false (88926) (.cut 145704 136044 true (-66875) (.price 138023 136044 (98784) (98783))
  (.price 145704 136044 (90864) (90863)))
  (.cut 145704 122371 true (-66875) (.price 138023 122371 (95484) (95483))
  (.cut 145704 122371 false (98389) (.price 145704 122371 (89557) (89556))
  (.cut 145704 114295 true (-60188) (.price 142018 114295 (90841) (90840))
  (.price 145704 114295 (87264) (87263)))))))
private theorem test6_1 : verify chart6 Soft233.table.depth .six part6_1 ⟨70000,-107000,107852,-53500⟩=true := by decide +kernel

def part6_2 : Tree := (.cut 129659 105226 true (-92295) (.cut 119601 105226 true (-98761) (.price 113959 105226 (104425) (104424))
  (.price 119601 105226 (101648) (101647)))
  (.cut 129659 105226 false (118755) (.cut 129659 105226 true (-85829) (.price 124822 105226 (99643) (99642))
  (.price 129659 105226 (97394) (97393)))
  (.cut 129659 93297 true (-85829) (.price 124822 93297 (98674) (98673))
  (.cut 129659 93297 false (124207) (.price 129659 93297 (96593) (96592))
  (.cut 129659 86617 true (-82596) (.price 127287 86617 (96706) (96705))
  (.price 129659 86617 (95332) (95331)))))))
private theorem test6_2 : verify chart6 Soft233.table.depth .six part6_2 ⟨107852,-105226,145704,-79363⟩=true := by decide +kernel

def part6_3 : Tree := (.cut 145704 105226 true (-66432) (.cut 138297 105226 false (117315) (.cut 138297 105226 true (-72898) (.price 134142 105226 (95163) (95162))
  (.price 138297 105226 (92551) (92550)))
  (.cut 138297 94976 true (-72898) (.price 134142 94976 (93959) (93958))
  (.cut 138297 94976 false (122046) (.price 138297 94976 (91993) (91992))
  (.cut 138297 89328 true (-69665) (.price 136259 89328 (92169) (92168))
  (.price 138297 89328 (90859) (90858))))))
  (.cut 145704 105226 false (117315) (.cut 145704 105226 true (-59966) (.price 142145 105226 (89684) (89683))
  (.price 145704 105226 (86449) (86448)))
  (.cut 145704 94976 true (-59966) (.cut 142145 94976 false (122046) (.price 142145 94976 (89192) (89191))
  (.cut 142145 89328 true (-63199) (.price 140258 89328 (89470) (89469))
  (.price 142145 89328 (88061) (88060))))
  (.cut 145704 94976 false (122046) (.cut 145704 94976 true (-56733) (.price 143960 94976 (87003) (87002))
  (.price 145704 94976 (85313) (85312)))
  (.cut 145704 89328 true (-56733) (.price 143960 89328 (86569) (86568))
  (.price 145704 89328 (84949) (84948)))))))
private theorem test6_3 : verify chart6 Soft233.table.depth .six part6_3 ⟨107852,-79363,126778,-53500⟩=true := by decide +kernel

def part6_4_0_0 : Tree := (.cut 134142 83273 false 130460 (.cut 134142 83273 true (-76131) (.price 131943 83273 94096 94095)
  (.price 134142 83273 92948 92947))
  (.cut 134142 78243 true (-75571) (.price 132330 78243 93581 93580)
  (.cut 134142 78243 false 132301 (.price 134142 78243 92633 92632)
  (.cut 134142 75613 true (-74235) (.price 133243 75613 92774 92773)
  (.price 134142 75613 92184 92183)))))
private theorem test6_4_0_0 : verify chart6 Soft233.table.depth .six part6_4_0_0 (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true false (-66432)) 138297 83273) true false (-72898))=true := by decide +kernel
def part6_4_0_1_0 : Tree := (.cut 138297 83273 true (-69665) (.cut 136259 83273 false 129657 (.price 136259 83273 91839 91838)
  (.cut 136259 79366 true (-71282) (.price 135210 79366 91821 91820)
  (.price 136259 79366 91203 91202)))
  (.price 138297 83273 86064 90684))
private theorem test6_4_0_1_0 : verify chart6 Soft233.table.depth .six part6_4_0_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true false (-66432)) 138297 83273) true true (-72898)) 138297 83273) false false 132537)=true := by decide +kernel
def part6_4_0_1_1 : Tree := (.cut 138297 75269 true (-69665) (.cut 136259 75269 false 134398 (.cut 136259 75269 true (-71282) (.cut 135210 75269 false 133467 (.price 135210 75269 91716 91715)
  (.cut 135210 73903 true (-72090) (.price 134679 73903 91763 91762)
  (.price 135210 73903 91450 91449)))
  (.cut 136259 75269 false 133467 (.price 136259 75269 91099 91098)
  (.cut 136259 73903 true (-70474) (.price 135737 73903 91151 91150)
  (.price 136259 73903 90828 90827))))
  (.cut 136259 72514 true (-71090) (.cut 135336 72514 true (-71802) (.price 134869 72514 91578 91577)
  (.price 135336 72514 91273 91272))
  (.cut 136259 72514 false 135328 (.cut 136259 72514 true (-70378) (.price 135799 72514 90980 90979)
  (.price 136259 72514 90710 90709))
  (.cut 136259 71102 true (-70378) (.price 135799 71102 90931 90930)
  (.cut 136259 71102 false 135793 (.price 136259 71102 90659 90658)
  (.cut 136259 70387 true (-70022) (.price 136029 70387 90695 90694)
  (.price 136259 70387 90544 90543)))))))
  (.price 138297 75269 86064 90684))
private theorem test6_4_0_1_1 : verify chart6 Soft233.table.depth .six part6_4_0_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true false (-66432)) 138297 83273) true true (-72898)) 138297 83273) false true 132537)=true := by decide +kernel
def part6_4_0_1 : Tree := .cut 138297 83273 false 132537 part6_4_0_1_0 part6_4_0_1_1
private theorem test6_4_0_1 : verify chart6 Soft233.table.depth .six part6_4_0_1 (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true false (-66432)) 138297 83273) true true (-72898))=true := by
  unfold part6_4_0_1
  apply join6
  · decide +kernel
  · exact test6_4_0_1_0
  · exact test6_4_0_1_1
def part6_4_0 : Tree := .cut 138297 83273 true (-72898) part6_4_0_0 part6_4_0_1
private theorem test6_4_0 : verify chart6 Soft233.table.depth .six part6_4_0 (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true false (-66432))=true := by
  unfold part6_4_0
  apply join6
  · decide +kernel
  · exact test6_4_0_0
  · exact test6_4_0_1
def part6_4_1_0_0 : Tree := (.cut 142145 83273 false 131509 (.cut 142145 83273 true (-63199) (.price 140258 83273 84541 89161)
  (.cut 142145 83273 false 129143 (.price 142145 83273 87824 87823)
  (.cut 142145 80077 true (-61583) (.price 141211 80077 87983 87982)
  (.price 142145 80077 87272 87271))))
  (.cut 142145 76754 true (-63199) (.price 140258 76754 84541 89161)
  (.cut 142145 76754 false 133875 (.cut 142145 76754 true (-61583) (.price 141211 76754 83018 88400)
  (.price 142145 76754 82257 87638))
  (.cut 142145 73297 true (-61583) (.price 141211 73297 83018 88400)
  (.price 142145 73297 82257 87638)))))
private theorem test6_4_1_0_0 : verify chart6 Soft233.table.depth .six part6_4_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false false 136241) 145704 83273) true false (-59966))=true := by decide +kernel
def part6_4_1_0_1 : Tree := (.cut 145704 83273 false 131509 (.cut 145704 83273 true (-56733) (.cut 143960 83273 false 129143 (.cut 143960 83273 true (-58350) (.price 143061 83273 86748 86747)
  (.price 143960 83273 85965 85964))
  (.cut 143960 80077 true (-58350) (.price 143061 80077 86534 86533)
  (.price 143960 80077 85746 85745)))
  (.cut 145704 83273 false 129143 (.cut 145704 83273 true (-55117) (.price 144840 83273 85177 85176)
  (.price 145704 83273 84382 84381))
  (.cut 145704 80077 true (-55117) (.price 144840 80077 84971 84970)
  (.price 145704 80077 84193 84192))))
  (.cut 145704 76754 true (-56733) (.cut 143960 76754 false 133875 (.cut 143960 76754 true (-58350) (.price 143061 76754 81495 86877)
  (.price 143960 76754 80734 86115))
  (.cut 143960 73297 true (-58350) (.price 143061 73297 81495 86877)
  (.price 143960 73297 80734 86115)))
  (.cut 145704 76754 false 133875 (.cut 145704 76754 true (-55117) (.price 144840 76754 79972 85354)
  (.price 145704 76754 79211 84592))
  (.cut 145704 73297 true (-55117) (.price 144840 73297 79972 85354)
  (.price 145704 73297 79211 84592)))))
private theorem test6_4_1_0_1 : verify chart6 Soft233.table.depth .six part6_4_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false false 136241) 145704 83273) true true (-59966))=true := by decide +kernel
def part6_4_1_0 : Tree := .cut 145704 83273 true (-59966) part6_4_1_0_0 part6_4_1_0_1
private theorem test6_4_1_0 : verify chart6 Soft233.table.depth .six part6_4_1_0 (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false false 136241)=true := by
  unfold part6_4_1_0
  apply join6
  · decide +kernel
  · exact test6_4_1_0_0
  · exact test6_4_1_0_1
def part6_4_1_1_0 : Tree := (.cut 142145 69693 true (-63199) (.price 140258 69693 84541 89161)
  (.cut 142145 69693 false 139193 (.cut 142145 69693 true (-61583) (.price 141211 69693 83018 88400)
  (.price 142145 69693 82257 87638))
  (.cut 142145 64970 true (-61583) (.price 141211 64970 83018 88400)
  (.price 142145 64970 82257 87638))))
private theorem test6_4_1_1_0 : verify chart6 Soft233.table.depth .six part6_4_1_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false true 136241) 145704 69693) true false (-59966))=true := by decide +kernel
def part6_4_1_1_1 : Tree := (.cut 145704 69693 false 140972 (.cut 145704 69693 true (-56733) (.cut 143960 69693 false 138606 (.cut 143960 69693 true (-58350) (.price 143061 69693 81495 86877)
  (.price 143960 69693 80734 86115))
  (.cut 143960 65931 true (-58350) (.price 143061 65931 81495 86877)
  (.price 143960 65931 80734 86115)))
  (.cut 145704 69693 false 138606 (.cut 145704 69693 true (-55117) (.price 144840 69693 79972 85354)
  (.price 145704 69693 79211 84592))
  (.cut 145704 65931 true (-55117) (.price 144840 65931 79972 85354)
  (.price 145704 65931 79211 84592))))
  (.cut 145704 61990 true (-56733) (.cut 143960 61990 true (-58350) (.price 143061 61990 81495 86877)
  (.price 143960 61990 80734 86115))
  (.cut 145704 61990 false 143338 (.cut 145704 61990 true (-55117) (.price 144840 61990 79972 85354)
  (.price 145704 61990 79211 84592))
  (.cut 145704 57854 true (-55117) (.price 144840 57854 79972 85354)
  (.price 145704 57854 79211 84592)))))
private theorem test6_4_1_1_1 : verify chart6 Soft233.table.depth .six part6_4_1_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false true 136241) 145704 69693) true true (-59966))=true := by decide +kernel
def part6_4_1_1 : Tree := .cut 145704 69693 true (-59966) part6_4_1_1_0 part6_4_1_1_1
private theorem test6_4_1_1 : verify chart6 Soft233.table.depth .six part6_4_1_1 (halfCell (narrow (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432)) 145704 83273) false true 136241)=true := by
  unfold part6_4_1_1
  apply join6
  · decide +kernel
  · exact test6_4_1_1_0
  · exact test6_4_1_1_1
def part6_4_1 : Tree := .cut 145704 83273 false 136241 part6_4_1_0 part6_4_1_1
private theorem test6_4_1 : verify chart6 Soft233.table.depth .six part6_4_1 (halfCell (narrow ⟨126778,-79363,145704,-53500⟩ 145704 83273) true true (-66432))=true := by
  unfold part6_4_1
  apply join6
  · decide +kernel
  · exact test6_4_1_0
  · exact test6_4_1_1
def part6_4 : Tree := .cut 145704 83273 true (-66432) part6_4_0 part6_4_1
private theorem test6_4 : verify chart6 Soft233.table.depth .six part6_4 ⟨126778,-79363,145704,-53500⟩=true := by
  unfold part6_4
  apply join6
  · decide +kernel
  · exact test6_4_0
  · exact test6_4_1

def part6_5 : Tree := .cut 145704 105226 false (126778) part6_3 part6_4
private theorem test6_5 : verify chart6 Soft233.table.depth .six part6_5 ⟨107852,-79363,145704,-53500⟩=true := by
  unfold part6_5
  apply join6
  · decide +kernel
  · exact test6_3
  · exact test6_4

def part6_6 : Tree := .cut 145704 105226 true (-79363) part6_2 part6_5
private theorem test6_6 : verify chart6 Soft233.table.depth .six part6_6 ⟨107852,-107000,145704,-53500⟩=true := by
  unfold part6_6
  apply join6
  · decide +kernel
  · exact test6_2
  · exact test6_5

def part6_7 : Tree := .cut 145704 136044 false (107852) part6_1 part6_6
private theorem test6_7 : verify chart6 Soft233.table.depth .six part6_7 ⟨70000,-107000,165667,-53500⟩=true := by
  unfold part6_7
  apply join6
  · decide +kernel
  · exact test6_1
  · exact test6_6

def part6_8_0_0 : Tree := (.cut 157658 136044 true (-40125) (.cut 152212 136044 false 81958 (.stop 152212 136044)
  (.cut 152212 127762 true (-46813) (.price 149097 127762 84032 84031)
  (.cut 152212 127762 false 87937 (.stop 152212 127762)
  (.cut 152212 123164 true (-43469) (.price 150688 123164 80619 80618)
  (.cut 152212 123164 false 90926 (.cut 152212 123164 true (-41797) (.price 151459 123164 78909 78908)
  (.price 152212 123164 77365 77364))
  (.price 152212 120740 73724 78292))))))
  (.cut 157658 136044 false 81958 (.stop 157658 136044)
  (.cut 157658 127762 true (-33438) (.cut 155062 127762 false 87937 (.stop 155062 127762)
  (.cut 155062 123164 true (-36782) (.cut 153669 123164 false 90926 (.stop 153669 123164)
  (.price 153669 120740 72149 76717))
  (.cut 155062 123164 false 90926 (.stop 155062 123164)
  (.price 155062 120740 70574 75142))))
  (.stop 157658 127762))))
private theorem test6_8_0_0 : verify chart6 Soft233.table.depth .six part6_8_0_0 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false false 93916)=true := by decide +kernel
def part6_8_0_1_0_0 : Tree := (.cut 152212 118227 true (-46813) (.cut 149097 118227 false 99895 (.price 149097 118227 83582 83581)
  (.cut 149097 112922 true (-50157) (.price 147436 112922 84590 84589)
  (.price 149097 112922 82396 82395)))
  (.cut 152212 118227 false 99895 (.cut 152212 118227 true (-43469) (.price 150688 118227 80315 80314)
  (.price 152212 118227 73724 78292))
  (.cut 152212 112922 true (-43469) (.price 150688 112922 80075 80074)
  (.price 152212 112922 73724 78292))))
private theorem test6_8_0_1_0_0 : verify chart6 Soft233.table.depth .six part6_8_0_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false true 93916) 157658 118227) true false (-40125)) 152212 118227) false false 105874)=true := by decide +kernel
def part6_8_0_1_0_1 : Tree := (.cut 152212 107212 true (-46813) (.cut 149097 107212 false 111853 (.cut 149097 107212 true (-50157) (.price 147436 107212 84189 84188)
  (.price 149097 107212 82092 82091))
  (.cut 149097 101049 true (-50157) (.price 147436 101049 83799 83798)
  (.price 149097 101049 81805 81804)))
  (.cut 152212 107212 false 111853 (.cut 152212 107212 true (-43469) (.cut 150688 107212 false 108863 (.cut 150688 107212 true (-45141) (.price 149901 107212 80683 80682)
  (.price 150688 107212 79511 79510))
  (.cut 150688 104191 true (-45141) (.price 149901 104191 80555 80554)
  (.price 150688 104191 79415 79414)))
  (.price 152212 107212 73724 78292))
  (.cut 152212 101049 true (-43469) (.cut 150688 101049 false 114843 (.cut 150688 101049 true (-45141) (.price 149901 101049 80443 80442)
  (.price 150688 101049 79319 79318))
  (.cut 150688 97780 true (-45141) (.price 149901 97780 80331 80330)
  (.price 150688 97780 79239 79238)))
  (.price 152212 101049 73724 78292))))
private theorem test6_8_0_1_0_1 : verify chart6 Soft233.table.depth .six part6_8_0_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false true 93916) 157658 118227) true false (-40125)) 152212 118227) false true 105874)=true := by decide +kernel
def part6_8_0_1_0 : Tree := .cut 152212 118227 false 105874 part6_8_0_1_0_0 part6_8_0_1_0_1
private theorem test6_8_0_1_0 : verify chart6 Soft233.table.depth .six part6_8_0_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false true 93916) 157658 118227) true false (-40125))=true := by
  unfold part6_8_0_1_0
  apply join6
  · decide +kernel
  · exact test6_8_0_1_0_0
  · exact test6_8_0_1_0_1
def part6_8_0_1_1 : Tree := (.cut 157658 118227 false 105874 (.cut 157658 118227 true (-33438) (.cut 155062 118227 false 99895 (.cut 155062 118227 true (-36782) (.price 153669 118227 72149 76717)
  (.price 155062 118227 70574 75142))
  (.cut 155062 112922 true (-36782) (.price 153669 112922 72149 76717)
  (.price 155062 112922 70574 75142)))
  (.cut 157658 118227 false 99895 (.cut 157658 118227 true (-30094) (.price 156391 118227 68999 73567)
  (.price 157658 118227 67424 71992))
  (.cut 157658 112922 true (-30094) (.price 156391 112922 68999 73567)
  (.price 157658 112922 67424 71992))))
  (.cut 157658 107212 true (-33438) (.cut 155062 107212 false 111853 (.cut 155062 107212 true (-36782) (.price 153669 107212 72149 76717)
  (.price 155062 107212 70574 75142))
  (.cut 155062 101049 true (-36782) (.price 153669 101049 72149 76717)
  (.price 155062 101049 70574 75142)))
  (.cut 157658 107212 false 111853 (.cut 157658 107212 true (-30094) (.price 156391 107212 68999 73567)
  (.price 157658 107212 67424 71992))
  (.cut 157658 101049 true (-30094) (.price 156391 101049 68999 73567)
  (.price 157658 101049 67424 71992)))))
private theorem test6_8_0_1_1 : verify chart6 Soft233.table.depth .six part6_8_0_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false true 93916) 157658 118227) true true (-40125))=true := by decide +kernel
def part6_8_0_1 : Tree := .cut 157658 118227 true (-40125) part6_8_0_1_0 part6_8_0_1_1
private theorem test6_8_0_1 : verify chart6 Soft233.table.depth .six part6_8_0_1 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750)) 157658 136044) false true 93916)=true := by
  unfold part6_8_0_1
  apply join6
  · decide +kernel
  · exact test6_8_0_1_0
  · exact test6_8_0_1_1
def part6_8_0 : Tree := .cut 157658 136044 false 93916 part6_8_0_0 part6_8_0_1
private theorem test6_8_0 : verify chart6 Soft233.table.depth .six part6_8_0 (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true false (-26750))=true := by
  unfold part6_8_0
  apply join6
  · decide +kernel
  · exact test6_8_0_0
  · exact test6_8_0_1
def part6_8_1_0 : Tree := (.stop 165667 136044)
private theorem test6_8_1_0 : verify chart6 Soft233.table.depth .six part6_8_1_0 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true true (-26750)) 165667 136044) false false 93916)=true := by decide +kernel
def part6_8_1_1_0 : Tree := (.cut 162122 118227 false 105874 (.cut 162122 118227 true (-20063) (.cut 160008 118227 false 99895 (.cut 160008 118227 true (-23407) (.price 158863 118227 65849 70417)
  (.price 160008 118227 64274 68842))
  (.cut 160008 112922 true (-23407) (.price 158863 112922 65849 70417)
  (.price 160008 112922 64274 68842)))
  (.cut 162122 118227 false 99895 (.cut 162122 118227 true (-16719) (.price 161094 118227 62511 62510)
  (.price 162122 118227 59902 59901))
  (.cut 162122 112922 true (-16719) (.price 161094 112922 62699 67267)
  (.price 162122 112922 60270 60269))))
  (.cut 162122 107212 true (-20063) (.cut 160008 107212 false 111853 (.cut 160008 107212 true (-23407) (.price 158863 107212 65849 70417)
  (.price 160008 107212 64274 68842))
  (.cut 160008 101049 true (-23407) (.price 158863 101049 65849 70417)
  (.price 160008 101049 64274 68842)))
  (.cut 162122 107212 false 111853 (.cut 162122 107212 true (-16719) (.price 161094 107212 62699 67267)
  (.price 162122 107212 60574 60573))
  (.cut 162122 101049 true (-16719) (.price 161094 101049 62699 67267)
  (.price 162122 101049 60846 60845)))))
private theorem test6_8_1_1_0 : verify chart6 Soft233.table.depth .six part6_8_1_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true true (-26750)) 165667 136044) false true 93916) 165667 118227) true false (-13375))=true := by decide +kernel
def part6_8_1_1_1 : Tree := (.cut 165667 118227 false 105874 (.cut 165667 118227 true (-6688) (.price 164006 118227 57198 57197)
  (.price 165667 118227 52812 52811))
  (.cut 165667 107212 true (-6688) (.price 164006 107212 58016 58015)
  (.price 165667 107212 54115 54114)))
private theorem test6_8_1_1_1 : verify chart6 Soft233.table.depth .six part6_8_1_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true true (-26750)) 165667 136044) false true 93916) 165667 118227) true true (-13375))=true := by decide +kernel
def part6_8_1_1 : Tree := .cut 165667 118227 true (-13375) part6_8_1_1_0 part6_8_1_1_1
private theorem test6_8_1_1 : verify chart6 Soft233.table.depth .six part6_8_1_1 (halfCell (narrow (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true true (-26750)) 165667 136044) false true 93916)=true := by
  unfold part6_8_1_1
  apply join6
  · decide +kernel
  · exact test6_8_1_1_0
  · exact test6_8_1_1_1
def part6_8_1 : Tree := .cut 165667 136044 false 93916 part6_8_1_0 part6_8_1_1
private theorem test6_8_1 : verify chart6 Soft233.table.depth .six part6_8_1 (halfCell (narrow ⟨70000,-53500,117833,0⟩ 165667 136044) true true (-26750))=true := by
  unfold part6_8_1
  apply join6
  · decide +kernel
  · exact test6_8_1_0
  · exact test6_8_1_1
def part6_8 : Tree := .cut 165667 136044 true (-26750) part6_8_0 part6_8_1
private theorem test6_8 : verify chart6 Soft233.table.depth .six part6_8 ⟨70000,-53500,117833,0⟩=true := by
  unfold part6_8
  apply join6
  · decide +kernel
  · exact test6_8_0
  · exact test6_8_1

def part6_9_0_0_0 : Tree := (.cut 149097 94376 false 122811 (.cut 149097 94376 true (-50157) (.price 147436 94376 83483 83482)
  (.cut 149097 94376 false 120322 (.cut 149097 94376 true (-48485) (.price 148275 94376 82264 82263)
  (.price 149097 94376 81257 81256))
  (.cut 149097 91431 true (-48485) (.price 148275 91431 82125 82124)
  (.price 149097 91431 81136 81135))))
  (.cut 149097 88378 true (-50157) (.cut 147436 88378 false 125300 (.cut 147436 88378 true (-51829) (.price 146579 88378 83824 83823)
  (.price 147436 88378 82945 82944))
  (.cut 147436 85211 true (-51829) (.price 146579 85211 83648 83647)
  (.price 147436 85211 82779 82778)))
  (.cut 149097 88378 false 125300 (.cut 149097 88378 true (-48485) (.price 148275 88378 81987 81986)
  (.price 149097 88378 81022 81021))
  (.cut 149097 85211 true (-48485) (.price 148275 85211 81848 81847)
  (.price 149097 85211 80904 80903)))))
private theorem test6_9_0_0_0 : verify chart6 Soft233.table.depth .six part6_9_0_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false false 127789) 152212 94376) true false (-46813))=true := by decide +kernel
def part6_9_0_0_1 : Tree := (.cut 152212 94376 false 122811 (.cut 152212 94376 true (-43469) (.cut 150688 94376 false 120322 (.cut 150688 94376 true (-45141) (.price 149901 94376 80235 80234)
  (.price 150688 94376 79168 79167))
  (.cut 150688 91431 true (-45141) (.price 149901 91431 80148 80147)
  (.price 150688 91431 74512 79867)))
  (.price 152212 94376 73724 78292))
  (.cut 152212 88378 true (-43469) (.cut 150688 88378 false 125300 (.cut 150688 88378 true (-45141) (.price 149901 88378 80038 80037)
  (.price 150688 88378 74512 79867))
  (.cut 150688 85211 true (-45141) (.price 149901 85211 75299 80655)
  (.price 150688 85211 74512 79867)))
  (.price 152212 88378 73724 78292)))
private theorem test6_9_0_0_1 : verify chart6 Soft233.table.depth .six part6_9_0_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false false 127789) 152212 94376) true true (-46813))=true := by decide +kernel
def part6_9_0_0 : Tree := .cut 152212 94376 true (-46813) part6_9_0_0_0 part6_9_0_0_1
private theorem test6_9_0_0 : verify chart6 Soft233.table.depth .six part6_9_0_0 (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false false 127789)=true := by
  unfold part6_9_0_0
  apply join6
  · decide +kernel
  · exact test6_9_0_0_0
  · exact test6_9_0_0_1
def part6_9_0_1_0 : Tree := (.cut 149097 81921 false 132767 (.cut 149097 81921 true (-50157) (.cut 147436 81921 false 130278 (.cut 147436 81921 true (-51829) (.price 146579 81921 83466 83465)
  (.price 147436 81921 82619 82618))
  (.cut 147436 78499 true (-51829) (.price 146579 78499 78449 83805)
  (.price 147436 78499 77662 83017)))
  (.cut 149097 81921 false 130278 (.cut 149097 81921 true (-48485) (.price 148275 81921 81704 81703)
  (.price 149097 81921 76087 81442))
  (.cut 149097 78499 true (-48485) (.price 148275 78499 76874 82230)
  (.price 149097 78499 76087 81442))))
  (.cut 149097 74934 true (-50157) (.cut 147436 74934 false 135256 (.cut 147436 74934 true (-51829) (.price 146579 74934 78449 83805)
  (.price 147436 74934 77662 83017))
  (.cut 147436 71212 true (-51829) (.price 146579 71212 78449 83805)
  (.price 147436 71212 77662 83017)))
  (.cut 149097 74934 false 135256 (.cut 149097 74934 true (-48485) (.price 148275 74934 76874 82230)
  (.price 149097 74934 76087 81442))
  (.cut 149097 71212 true (-48485) (.price 148275 71212 76874 82230)
  (.price 149097 71212 76087 81442)))))
private theorem test6_9_0_1_0 : verify chart6 Soft233.table.depth .six part6_9_0_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false true 127789) 152212 81921) true false (-46813))=true := by decide +kernel
def part6_9_0_1_1 : Tree := (.cut 152212 81921 false 132767 (.cut 152212 81921 true (-43469) (.cut 150688 81921 false 130278 (.cut 150688 81921 true (-45141) (.price 149901 81921 75299 80655)
  (.price 150688 81921 74512 79867))
  (.cut 150688 78499 true (-45141) (.price 149901 78499 75299 80655)
  (.price 150688 78499 74512 79867)))
  (.price 152212 81921 73724 78292))
  (.cut 152212 74934 true (-43469) (.cut 150688 74934 false 135256 (.cut 150688 74934 true (-45141) (.price 149901 74934 75299 80655)
  (.price 150688 74934 74512 79867))
  (.cut 150688 71212 true (-45141) (.price 149901 71212 75299 80655)
  (.price 150688 71212 74512 79867)))
  (.price 152212 74934 73724 78292)))
private theorem test6_9_0_1_1 : verify chart6 Soft233.table.depth .six part6_9_0_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false true 127789) 152212 81921) true true (-46813))=true := by decide +kernel
def part6_9_0_1 : Tree := .cut 152212 81921 true (-46813) part6_9_0_1_0 part6_9_0_1_1
private theorem test6_9_0_1 : verify chart6 Soft233.table.depth .six part6_9_0_1 (halfCell (narrow (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125)) 152212 94376) false true 127789)=true := by
  unfold part6_9_0_1
  apply join6
  · decide +kernel
  · exact test6_9_0_1_0
  · exact test6_9_0_1_1
def part6_9_0 : Tree := .cut 152212 94376 false 127789 part6_9_0_0 part6_9_0_1
private theorem test6_9_0 : verify chart6 Soft233.table.depth .six part6_9_0 (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true false (-40125))=true := by
  unfold part6_9_0
  apply join6
  · decide +kernel
  · exact test6_9_0_0
  · exact test6_9_0_1
def part6_9_1 : Tree := (.cut 157658 94376 false 127789 (.cut 157658 94376 true (-33438) (.cut 155062 94376 false 122811 (.cut 155062 94376 true (-36782) (.price 153669 94376 72149 76717)
  (.price 155062 94376 70574 75142))
  (.cut 155062 88378 true (-36782) (.price 153669 88378 72149 76717)
  (.price 155062 88378 70574 75142)))
  (.cut 157658 94376 false 122811 (.cut 157658 94376 true (-30094) (.price 156391 94376 68999 73567)
  (.price 157658 94376 67424 71992))
  (.cut 157658 88378 true (-30094) (.price 156391 88378 68999 73567)
  (.price 157658 88378 67424 71992))))
  (.cut 157658 81921 true (-33438) (.cut 155062 81921 false 132767 (.cut 155062 81921 true (-36782) (.price 153669 81921 72149 76717)
  (.price 155062 81921 70574 75142))
  (.cut 155062 74934 true (-36782) (.price 153669 74934 72149 76717)
  (.price 155062 74934 70574 75142)))
  (.cut 157658 81921 false 132767 (.cut 157658 81921 true (-30094) (.price 156391 81921 68999 73567)
  (.price 157658 81921 67424 71992))
  (.cut 157658 74934 true (-30094) (.price 156391 74934 68999 73567)
  (.price 157658 74934 67424 71992)))))
private theorem test6_9_1 : verify chart6 Soft233.table.depth .six part6_9_1 (halfCell (narrow ⟨117833,-53500,137745,-26750⟩ 157658 94376) true true (-40125))=true := by decide +kernel
def part6_9 : Tree := .cut 157658 94376 true (-40125) part6_9_0 part6_9_1
private theorem test6_9 : verify chart6 Soft233.table.depth .six part6_9 ⟨117833,-53500,137745,-26750⟩=true := by
  unfold part6_9
  apply join6
  · decide +kernel
  · exact test6_9_0
  · exact test6_9_1

def part6_10_0_0_0 : Tree := (.cut 149097 67320 false 141361 (.cut 149097 67320 true (-50157) (.cut 147436 67320 false 139553 (.cut 147436 67320 true (-51829) (.price 146579 67320 78449 83805)
  (.price 147436 67320 77662 83017))
  (.cut 147436 64376 true (-51829) (.price 146579 64376 78449 83805)
  (.price 147436 64376 77662 83017)))
  (.cut 149097 67320 false 139553 (.cut 149097 67320 true (-48485) (.price 148275 67320 76874 82230)
  (.price 149097 67320 76087 81442))
  (.cut 149097 64376 true (-48485) (.price 148275 64376 76874 82230)
  (.price 149097 64376 76087 81442))))
  (.cut 149097 61324 true (-50157) (.cut 147436 61324 false 143169 (.cut 147436 61324 true (-51829) (.price 146579 61324 78449 83805)
  (.price 147436 61324 77662 83017))
  (.cut 147436 58157 true (-51829) (.price 146579 58157 78449 83805)
  (.price 147436 58157 77662 83017)))
  (.cut 149097 61324 false 143169 (.cut 149097 61324 true (-48485) (.price 148275 61324 76874 82230)
  (.price 149097 61324 76087 81442))
  (.cut 149097 58157 true (-48485) (.price 148275 58157 76874 82230)
  (.price 149097 58157 76087 81442)))))
private theorem test6_10_0_0_0 : verify chart6 Soft233.table.depth .six part6_10_0_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true false (-40125)) 152212 67320) false false 144978) 152212 67320) true false (-46813))=true := by decide +kernel
def part6_10_0_0_1 : Tree := (.cut 152212 67320 false 141361 (.cut 152212 67320 true (-43469) (.cut 150688 67320 false 139553 (.cut 150688 67320 true (-45141) (.price 149901 67320 75299 80655)
  (.price 150688 67320 74512 79867))
  (.cut 150688 64376 true (-45141) (.price 149901 64376 75299 80655)
  (.price 150688 64376 74512 79867)))
  (.price 152212 67320 73724 78292))
  (.cut 152212 61324 true (-43469) (.cut 150688 61324 false 143169 (.cut 150688 61324 true (-45141) (.price 149901 61324 75299 80655)
  (.price 150688 61324 74512 79867))
  (.cut 150688 58157 true (-45141) (.price 149901 58157 75299 80655)
  (.price 150688 58157 74512 79867)))
  (.price 152212 61324 73724 78292)))
private theorem test6_10_0_0_1 : verify chart6 Soft233.table.depth .six part6_10_0_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true false (-40125)) 152212 67320) false false 144978) 152212 67320) true true (-46813))=true := by decide +kernel
def part6_10_0_0 : Tree := .cut 152212 67320 true (-46813) part6_10_0_0_0 part6_10_0_0_1
private theorem test6_10_0_0 : verify chart6 Soft233.table.depth .six part6_10_0_0 (halfCell (narrow (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true false (-40125)) 152212 67320) false false 144978)=true := by
  unfold part6_10_0_0
  apply join6
  · decide +kernel
  · exact test6_10_0_0_0
  · exact test6_10_0_0_1
def part6_10_0_1 : Tree := (.cut 152212 54861 true (-46813) (.cut 149097 54861 true (-50157) (.cut 147436 54861 true (-51829) (.price 146579 54861 78449 83805)
  (.price 147436 54861 77662 83017))
  (.cut 149097 54861 false 147037 (.cut 149097 54861 true (-48485) (.price 148275 54861 76874 82230)
  (.price 149097 54861 76087 81442))
  (.cut 149097 50939 true (-48485) (.price 148275 50939 76874 82230)
  (.price 149097 50939 76087 81442))))
  (.cut 152212 54861 false 148595 (.cut 152212 54861 true (-43469) (.cut 150688 54861 false 146786 (.cut 150688 54861 true (-45141) (.price 149901 54861 75299 80655)
  (.price 150688 54861 74512 79867))
  (.cut 150688 51427 true (-45141) (.price 149901 51427 75299 80655)
  (.price 150688 51427 74512 79867)))
  (.price 152212 54861 73724 78292))
  (.cut 152212 47838 true (-43469) (.cut 150688 47838 true (-45141) (.price 149901 47838 75299 80655)
  (.price 150688 47838 74512 79867))
  (.price 152212 47838 73724 78292))))
private theorem test6_10_0_1 : verify chart6 Soft233.table.depth .six part6_10_0_1 (halfCell (narrow (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true false (-40125)) 152212 67320) false true 144978)=true := by decide +kernel
def part6_10_0 : Tree := .cut 152212 67320 false 144978 part6_10_0_0 part6_10_0_1
private theorem test6_10_0 : verify chart6 Soft233.table.depth .six part6_10_0 (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true false (-40125))=true := by
  unfold part6_10_0
  apply join6
  · decide +kernel
  · exact test6_10_0_0
  · exact test6_10_0_1
def part6_10_1 : Tree := (.cut 157658 67320 false 147701 (.cut 157658 67320 true (-33438) (.cut 155062 67320 false 142723 (.cut 155062 67320 true (-36782) (.price 153669 67320 72149 76717)
  (.price 155062 67320 70574 75142))
  (.cut 155062 58950 true (-36782) (.price 153669 58950 72149 76717)
  (.price 155062 58950 70574 75142)))
  (.cut 157658 67320 false 142723 (.cut 157658 67320 true (-30094) (.price 156391 67320 68999 73567)
  (.price 157658 67320 67424 71992))
  (.cut 157658 58950 true (-30094) (.price 156391 58950 68999 73567)
  (.price 157658 58950 67424 71992))))
  (.cut 157658 49632 true (-33438) (.cut 155062 49632 false 151381 (.cut 155062 49632 true (-36782) (.price 153669 49632 72149 76717)
  (.price 155062 49632 70574 75142))
  (.cut 155062 41967 true (-36782) (.price 153669 41967 72149 76717)
  (.price 155062 41967 70574 75142)))
  (.cut 157658 49632 false 152679 (.cut 157658 49632 true (-30094) (.price 156391 49632 68999 73567)
  (.price 157658 49632 67424 71992))
  (.cut 157658 39070 true (-30094) (.price 156391 39070 68999 73567)
  (.price 157658 39070 67424 71992)))))
private theorem test6_10_1 : verify chart6 Soft233.table.depth .six part6_10_1 (halfCell (narrow ⟨137745,-53500,157658,-26750⟩ 157658 67320) true true (-40125))=true := by decide +kernel
def part6_10 : Tree := .cut 157658 67320 true (-40125) part6_10_0 part6_10_1
private theorem test6_10 : verify chart6 Soft233.table.depth .six part6_10 ⟨137745,-53500,157658,-26750⟩=true := by
  unfold part6_10
  apply join6
  · decide +kernel
  · exact test6_10_0
  · exact test6_10_1

def part6_11 : Tree := .cut 157658 94376 false (137745) part6_9 part6_10
private theorem test6_11 : verify chart6 Soft233.table.depth .six part6_11 ⟨117833,-53500,165667,-26750⟩=true := by
  unfold part6_11
  apply join6
  · decide +kernel
  · exact test6_9
  · exact test6_10

def part6_12_0_0 : Tree := (.cut 162122 94376 false 129791 (.cut 162122 94376 true (-20063) (.cut 160008 94376 false 123812 (.cut 160008 94376 true (-23407) (.price 158863 94376 65849 70417)
  (.price 160008 94376 64274 68842))
  (.cut 160008 87119 true (-23407) (.price 158863 87119 65849 70417)
  (.price 160008 87119 64274 68842)))
  (.cut 162122 94376 false 123812 (.cut 162122 94376 true (-16719) (.price 161094 94376 62699 67267)
  (.price 162122 94376 61054 61053))
  (.cut 162122 87119 true (-16719) (.price 161094 87119 62699 67267)
  (.price 162122 87119 61124 65692))))
  (.cut 162122 79180 true (-20063) (.cut 160008 79180 false 135770 (.cut 160008 79180 true (-23407) (.price 158863 79180 65849 70417)
  (.price 160008 79180 64274 68842))
  (.cut 160008 70423 true (-23407) (.price 158863 70423 65849 70417)
  (.price 160008 70423 64274 68842)))
  (.cut 162122 79180 false 135770 (.cut 162122 79180 true (-16719) (.price 161094 79180 62699 67267)
  (.price 162122 79180 61124 65692))
  (.cut 162122 70423 true (-16719) (.price 161094 70423 62699 67267)
  (.price 162122 70423 61124 65692)))))
private theorem test6_12_0_0 : verify chart6 Soft233.table.depth .six part6_12_0_0 (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false false 141750) 165667 94376) true false (-13375))=true := by decide +kernel
def part6_12_0_1 : Tree := (.cut 165667 94376 false 129791 (.cut 165667 94376 true (-6688) (.cut 164006 94376 false 123812 (.cut 164006 94376 true (-10032) (.price 163093 94376 59050 59049)
  (.price 164006 94376 57106 57105))
  (.cut 164006 87119 true (-10032) (.price 163093 87119 59322 59321)
  (.price 164006 87119 57465 57464)))
  (.price 165667 94376 55049 55048))
  (.cut 165667 79180 true (-6688) (.cut 164006 79180 false 135770 (.cut 164006 79180 true (-10032) (.price 163093 79180 59573 59572)
  (.price 164006 79180 57796 57795))
  (.cut 164006 70423 true (-10032) (.price 163093 70423 59549 64117)
  (.price 164006 70423 58226 58225)))
  (.cut 165667 79180 false 135770 (.price 165667 79180 55476 55475)
  (.cut 165667 70423 true (-3344) (.price 164864 70423 56617 56616)
  (.price 165667 70423 55091 55090)))))
private theorem test6_12_0_1 : verify chart6 Soft233.table.depth .six part6_12_0_1 (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false false 141750) 165667 94376) true true (-13375))=true := by decide +kernel
def part6_12_0 : Tree := .cut 165667 94376 true (-13375) part6_12_0_0 part6_12_0_1
private theorem test6_12_0 : verify chart6 Soft233.table.depth .six part6_12_0 (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false false 141750)=true := by
  unfold part6_12_0
  apply join6
  · decide +kernel
  · exact test6_12_0_0
  · exact test6_12_0_1
def part6_12_1_0_0 : Tree := (.cut 162122 60653 true (-20063) (.cut 160008 60653 false 146843 (.cut 160008 60653 true (-23407) (.price 158863 60653 65849 70417)
  (.price 160008 60653 64274 68842))
  (.cut 160008 51316 true (-23407) (.price 158863 51316 65849 70417)
  (.price 160008 51316 64274 68842)))
  (.cut 162122 60653 false 146843 (.cut 162122 60653 true (-16719) (.price 161094 60653 62699 67267)
  (.price 162122 60653 61124 65692))
  (.cut 162122 51316 true (-16719) (.price 161094 51316 62699 67267)
  (.price 162122 51316 61124 65692))))
private theorem test6_12_1_0_0 : verify chart6 Soft233.table.depth .six part6_12_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false true 141750) 165667 60653) true false (-13375)) 162122 60653) false false 151936)=true := by decide +kernel
def part6_12_1_0_1 : Tree := (.cut 162122 40741 true (-20063) (.cut 160008 40741 false 155972 (.cut 160008 40741 true (-23407) (.price 158863 40741 65849 70417)
  (.price 160008 40741 64274 68842))
  (.cut 160008 31165 true (-23407) (.price 158863 31165 65849 70417)
  (.price 160008 31165 64274 68842)))
  (.cut 162122 40741 false 157029 (.cut 162122 40741 true (-16719) (.cut 161094 40741 false 154482 (.cut 161094 40741 true (-18391) (.price 160559 40741 62699 68054)
  (.price 161094 40741 61911 67267))
  (.cut 161094 34848 true (-18391) (.price 160559 34848 62699 68054)
  (.price 161094 34848 61911 67267)))
  (.price 162122 40741 61124 65692))
  (.cut 162122 28429 true (-16719) (.cut 161094 28429 false 159061 (.cut 161094 28429 true (-18391) (.price 160559 28429 62699 68054)
  (.price 161094 28429 61911 67267))
  (.cut 161094 22840 true (-18391) (.price 160559 22840 62699 68054)
  (.price 161094 22840 61911 67267)))
  (.price 162122 28429 61124 65692))))
private theorem test6_12_1_0_1 : verify chart6 Soft233.table.depth .six part6_12_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false true 141750) 165667 60653) true false (-13375)) 162122 60653) false true 151936)=true := by decide +kernel
def part6_12_1_0 : Tree := .cut 162122 60653 false 151936 part6_12_1_0_0 part6_12_1_0_1
private theorem test6_12_1_0 : verify chart6 Soft233.table.depth .six part6_12_1_0 (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false true 141750) 165667 60653) true false (-13375))=true := by
  unfold part6_12_1_0
  apply join6
  · decide +kernel
  · exact test6_12_1_0_0
  · exact test6_12_1_0_1
def part6_12_1_1 : Tree := (.cut 165667 60653 false 153708 (.cut 165667 60653 true (-6688) (.cut 164006 60653 false 147729 (.cut 164006 60653 true (-10032) (.price 163093 60653 59549 64117)
  (.price 164006 60653 57974 62542))
  (.cut 164006 49576 true (-10032) (.price 163093 49576 59549 64117)
  (.price 164006 49576 57974 62542)))
  (.cut 165667 60653 false 147729 (.cut 165667 60653 true (-3344) (.price 164864 60653 56399 60967)
  (.price 165667 60653 55667 55666))
  (.cut 165667 49576 true (-3344) (.price 164864 49576 56399 60967)
  (.price 165667 49576 54824 59392))))
  (.cut 165667 36690 true (-6688) (.cut 164006 36690 false 158857 (.cut 164006 36690 true (-10032) (.price 163093 36690 59549 64117)
  (.price 164006 36690 57974 62542))
  (.cut 164006 23423 true (-10032) (.price 163093 23423 59549 64117)
  (.price 164006 23423 57974 62542)))
  (.cut 165667 36690 false 159687 (.cut 165667 36690 true (-3344) (.price 164864 36690 56399 60967)
  (.price 165667 36690 54824 59392))
  (.cut 165667 21018 true (-3344) (.price 164864 21018 56399 60967)
  (.price 165667 21018 54824 59392)))))
private theorem test6_12_1_1 : verify chart6 Soft233.table.depth .six part6_12_1_1 (halfCell (narrow (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false true 141750) 165667 60653) true true (-13375))=true := by decide +kernel
def part6_12_1 : Tree := .cut 165667 60653 true (-13375) part6_12_1_0 part6_12_1_1
private theorem test6_12_1 : verify chart6 Soft233.table.depth .six part6_12_1 (halfCell (narrow ⟨117833,-26750,165667,0⟩ 165667 94376) false true 141750)=true := by
  unfold part6_12_1
  apply join6
  · decide +kernel
  · exact test6_12_1_0
  · exact test6_12_1_1
def part6_12 : Tree := .cut 165667 94376 false 141750 part6_12_0 part6_12_1
private theorem test6_12 : verify chart6 Soft233.table.depth .six part6_12 ⟨117833,-26750,165667,0⟩=true := by
  unfold part6_12
  apply join6
  · decide +kernel
  · exact test6_12_0
  · exact test6_12_1

def part6_13 : Tree := .cut 165667 94376 true (-26750) part6_11 part6_12
private theorem test6_13 : verify chart6 Soft233.table.depth .six part6_13 ⟨117833,-53500,165667,0⟩=true := by
  unfold part6_13
  apply join6
  · decide +kernel
  · exact test6_11
  · exact test6_12

def part6_14 : Tree := .cut 165667 136044 false (117833) part6_8 part6_13
private theorem test6_14 : verify chart6 Soft233.table.depth .six part6_14 ⟨70000,-53500,165667,0⟩=true := by
  unfold part6_14
  apply join6
  · decide +kernel
  · exact test6_8
  · exact test6_13

def part6_15 : Tree := .cut 165667 136044 true (-53500) part6_7 part6_14
private theorem test6_15 : verify chart6 Soft233.table.depth .six part6_15 ⟨70000,-107000,165667,0⟩=true := by
  unfold part6_15
  apply join6
  · decide +kernel
  · exact test6_7
  · exact test6_14

def part6_16_0 : Tree := (.cut 165667 136044 true 26750 (.cut 165667 136044 false 93916 (.stop 165667 136044)
  (.cut 165667 118227 true 13375 (.price 165667 118227 48793 48792)
  (.price 162122 118227 41637 41636)))
  (.cut 157658 136044 false 93916 (.price 157658 136044 23642 23641)
  (.price 157658 118227 32700 32699)))
private theorem test6_16_0 : verify chart6 Soft233.table.depth .six part6_16_0 (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false false 117833)=true := by decide +kernel
def part6_16_1_0_0 : Tree := (.cut 165667 94376 true 13375 (.cut 165667 94376 false 129791 (.price 165667 94376 50385 50384)
  (.cut 165667 79180 true 6687 (.price 165667 79180 52905 52904)
  (.price 164007 79180 49981 49980)))
  (.cut 162122 94376 false 129791 (.price 162122 94376 44242 44241)
  (.cut 162122 79180 true 20062 (.price 162122 79180 47152 47151)
  (.price 160009 79180 44616 44615))))
private theorem test6_16_1_0_0 : verify chart6 Soft233.table.depth .six part6_16_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false false 141750)=true := by decide +kernel
def part6_16_1_0_1_0_0 : Tree := (.cut 165667 60653 true 6687 (.cut 165667 60653 false 147729 (.cut 165667 60653 true 3343 (.price 165667 60653 54163 54162)
  (.price 164865 60653 52752 52751))
  (.cut 165667 49576 true 3343 (.price 165667 49576 53248 57817)
  (.price 164865 49576 51674 56242)))
  (.price 164007 60653 50099 53091))
private theorem test6_16_1_0_1_0_0 : verify chart6 Soft233.table.depth .six part6_16_1_0_1_0_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false true 141750) 165667 60653) true false 13375) 165667 60653) false false 153708)=true := by decide +kernel
def part6_16_1_0_1_0_1 : Tree := (.cut 165667 36690 true 6687 (.cut 165667 36690 false 159687 (.cut 165667 36690 true 3343 (.price 165667 36690 53248 57817)
  (.price 164865 36690 51674 56242))
  (.cut 165667 21018 true 3343 (.price 165667 21018 53248 57817)
  (.cut 164865 21018 false 162276 (.price 164865 21018 51674 56242)
  (.cut 164865 12857 true 5015 (.price 164865 12857 51674 57029)
  (.price 164443 12857 50886 56242)))))
  (.cut 164007 36690 false 158857 (.cut 164007 36690 true 10031 (.price 164007 36690 50099 54666)
  (.price 163093 36690 48523 53091))
  (.cut 164007 23423 true 10031 (.cut 164007 23423 false 161432 (.price 164007 23423 50099 54666)
  (.cut 164007 15640 true 8359 (.price 164007 15640 50099 55454)
  (.price 163557 15640 49311 54666)))
  (.cut 163093 23423 false 160975 (.price 163093 23423 48523 53091)
  (.cut 163093 17095 true 11703 (.price 163093 17095 48523 53879)
  (.price 162615 17095 47736 53091))))))
private theorem test6_16_1_0_1_0_1 : verify chart6 Soft233.table.depth .six part6_16_1_0_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false true 141750) 165667 60653) true false 13375) 165667 60653) false true 153708)=true := by decide +kernel
def part6_16_1_0_1_0 : Tree := .cut 165667 60653 false 153708 part6_16_1_0_1_0_0 part6_16_1_0_1_0_1
private theorem test6_16_1_0_1_0 : verify chart6 Soft233.table.depth .six part6_16_1_0_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false true 141750) 165667 60653) true false 13375)=true := by
  unfold part6_16_1_0_1_0
  apply join6
  · decide +kernel
  · exact test6_16_1_0_1_0_0
  · exact test6_16_1_0_1_0_1
def part6_16_1_0_1_1 : Tree := (.cut 162122 60653 false 151936 (.cut 162122 60653 true 20062 (.price 162122 60653 46948 49941)
  (.price 160009 60653 45056 46791))
  (.cut 162122 40741 true 20062 (.cut 162122 40741 false 157029 (.cut 162122 40741 true 16718 (.price 162122 40741 46948 51517)
  (.price 161095 40741 45374 49941))
  (.cut 162122 28429 true 16718 (.cut 162122 28429 false 159575 (.price 162122 28429 46948 51517)
  (.cut 162122 21347 true 15046 (.price 162122 21347 46948 52304)
  (.price 161616 21347 46161 51517)))
  (.cut 161095 28429 false 159062 (.price 161095 28429 45374 49941)
  (.cut 161095 22837 true 18390 (.price 161095 22837 45374 50729)
  (.price 160559 22837 45056 49941)))))
  (.cut 160009 40741 false 155972 (.cut 160009 40741 true 23406 (.price 160009 40741 45056 48366)
  (.price 158863 40741 45056 46791))
  (.cut 160009 31165 true 23406 (.cut 160009 31165 false 157990 (.price 160009 31165 45056 48366)
  (.cut 160009 25844 true 21734 (.price 160009 25844 45056 49154)
  (.price 159443 25844 45056 48366)))
  (.cut 158863 31165 true 25078 (.price 158863 31165 45056 47579)
  (.price 158268 31165 45056 46791))))))
private theorem test6_16_1_0_1_1 : verify chart6 Soft233.table.depth .six part6_16_1_0_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false true 141750) 165667 60653) true true 13375)=true := by decide +kernel
def part6_16_1_0_1 : Tree := .cut 165667 60653 true 13375 part6_16_1_0_1_0 part6_16_1_0_1_1
private theorem test6_16_1_0_1 : verify chart6 Soft233.table.depth .six part6_16_1_0_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750) 165667 94376) false true 141750)=true := by
  unfold part6_16_1_0_1
  apply join6
  · decide +kernel
  · exact test6_16_1_0_1_0
  · exact test6_16_1_0_1_1
def part6_16_1_0 : Tree := .cut 165667 94376 false 141750 part6_16_1_0_0 part6_16_1_0_1
private theorem test6_16_1_0 : verify chart6 Soft233.table.depth .six part6_16_1_0 (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true false 26750)=true := by
  unfold part6_16_1_0
  apply join6
  · decide +kernel
  · exact test6_16_1_0_0
  · exact test6_16_1_0_1
def part6_16_1_1_0 : Tree := (.cut 157658 94376 true 40125 (.price 157658 94376 40252 40251)
  (.price 152212 94376 35607 35606))
private theorem test6_16_1_1_0 : verify chart6 Soft233.table.depth .six part6_16_1_1_0 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true true 26750) 157658 94376) false false 137745)=true := by decide +kernel
def part6_16_1_1_1 : Tree := (.cut 157658 67320 true 40125 (.cut 157658 67320 false 147701 (.cut 157658 67320 true 33437 (.price 157658 67320 43211 43210)
  (.price 155062 67320 41019 41018))
  (.cut 157658 49632 true 33437 (.cut 157658 49632 false 152679 (.cut 157658 49632 true 30093 (.price 157658 49632 44554 44553)
  (.price 156391 49632 43483 43482))
  (.cut 157658 39070 true 30093 (.cut 157658 39070 false 155168 (.price 157658 39070 44938 44937)
  (.cut 157658 33176 true 28421 (.cut 157658 33176 false 156413 (.price 157658 33176 45373 45372)
  (.cut 157658 30036 true 27585 (.price 157658 30036 45679 45678)
  (.price 157347 30036 45370 45369)))
  (.price 157032 33176 44941 44940)))
  (.cut 156391 39070 false 154535 (.price 156391 39070 43802 43801)
  (.cut 156391 34721 true 31765 (.price 156391 34721 44330 44329)
  (.price 155735 34721 43719 43718)))))
  (.cut 155062 49632 false 151381 (.price 155062 49632 41725 41724)
  (.cut 155062 41967 true 36781 (.price 155062 41967 42831 42830)
  (.price 153670 41967 41599 41598)))))
  (.cut 152212 67320 false 144978 (.price 152212 67320 37438 37437)
  (.cut 152212 54861 true 46812 (.price 152212 54861 39775 39774)
  (.price 149097 54861 37311 37310))))
private theorem test6_16_1_1_1 : verify chart6 Soft233.table.depth .six part6_16_1_1_1 (halfCell (narrow (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true true 26750) 157658 94376) false true 137745)=true := by decide +kernel
def part6_16_1_1 : Tree := .cut 157658 94376 false 137745 part6_16_1_1_0 part6_16_1_1_1
private theorem test6_16_1_1 : verify chart6 Soft233.table.depth .six part6_16_1_1 (halfCell (narrow (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833) 165667 94376) true true 26750)=true := by
  unfold part6_16_1_1
  apply join6
  · decide +kernel
  · exact test6_16_1_1_0
  · exact test6_16_1_1_1
def part6_16_1 : Tree := .cut 165667 94376 true 26750 part6_16_1_0 part6_16_1_1
private theorem test6_16_1 : verify chart6 Soft233.table.depth .six part6_16_1 (halfCell (narrow ⟨70000,0,165667,53500⟩ 165667 136044) false true 117833)=true := by
  unfold part6_16_1
  apply join6
  · decide +kernel
  · exact test6_16_1_0
  · exact test6_16_1_1
def part6_16 : Tree := .cut 165667 136044 false 117833 part6_16_0 part6_16_1
private theorem test6_16 : verify chart6 Soft233.table.depth .six part6_16 ⟨70000,0,165667,53500⟩=true := by
  unfold part6_16
  apply join6
  · decide +kernel
  · exact test6_16_0
  · exact test6_16_1

def part6_17 : Tree := (.cut 145704 136044 false (107852) (.cut 145704 136044 true (80250) (.cut 145704 136044 false (88926) (.price 145704 136044 (12241) (12240))
  (.price 145704 122371 (20424) (20423)))
  (.cut 129017 136044 false (94051) (.price 129017 129017 (11436) (11435))
  (.cut 129017 118112 true (93625) (.price 129017 118112 (16532) (16531))
  (.price 118476 118112 (13703) (13702)))))
  (.cut 145704 105226 true (79363) (.cut 145704 105226 false (126778) (.cut 145704 105226 true (66431) (.price 145704 105226 (28928) (28927))
  (.price 138298 105226 (25260) (25259)))
  (.cut 145704 83273 true (66431) (.cut 145704 83273 false (136241) (.price 145704 83273 (31663) (31662))
  (.cut 145704 69693 true (59965) (.price 145704 69693 (34655) (34654))
  (.price 142146 69693 (32271) (32270))))
  (.price 138298 83273 (28475) (28474))))
  (.cut 129659 105226 true (92294) (.cut 129659 105226 false (118755) (.price 129659 105226 (20461) (20460))
  (.price 129659 93297 (23266) (23265)))
  (.price 119601 105226 (17716) (17715)))))
private theorem test6_17 : verify chart6 Soft233.table.depth .six part6_17 ⟨70000,53500,165667,107000⟩=true := by decide +kernel

def part6_18 : Tree := .cut 165667 136044 true (53500) part6_16 part6_17
private theorem test6_18 : verify chart6 Soft233.table.depth .six part6_18 ⟨70000,0,165667,107000⟩=true := by
  unfold part6_18
  apply join6
  · decide +kernel
  · exact test6_16
  · exact test6_17

def plan6 : Tree := .cut 165667 136044 true (0) part6_15 part6_18
theorem run6 : verify chart6 Soft233.table.depth .six plan6 start=true := by
  unfold plan6
  apply join6
  · decide +kernel
  · exact test6_15
  · exact test6_18

end ElevenPilot.Pressure.Rim.Track
