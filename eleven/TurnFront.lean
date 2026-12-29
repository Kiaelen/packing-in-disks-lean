module
public import TurnIndex
public import TurnBatch000
public import TurnBatch025
public import TurnBatch050
public import TurnBatch075
public import TurnBatch100
public import TurnBatch125
@[expose] public section
namespace ElevenPilot.Front233
open Mesh Twelve StarterPanel
set_option maxHeartbeats 35000000
set_option maxRecDepth 16384

private theorem first25 : ValidPrefix 25 :=
  (extend 24 ⟨tile_ok24,row_ok24⟩
    (extend 23 ⟨tile_ok23,row_ok23⟩
    (extend 22 ⟨tile_ok22,row_ok22⟩
    (extend 21 ⟨tile_ok21,row_ok21⟩
    (extend 20 ⟨tile_ok20,row_ok20⟩
    (extend 19 ⟨tile_ok19,row_ok19⟩
    (extend 18 ⟨tile_ok18,row_ok18⟩
    (extend 17 ⟨tile_ok17,row_ok17⟩
    (extend 16 ⟨tile_ok16,row_ok16⟩
    (extend 15 ⟨tile_ok15,row_ok15⟩
    (extend 14 ⟨tile_ok14,row_ok14⟩
    (extend 13 ⟨tile_ok13,row_ok13⟩
    (extend 12 ⟨tile_ok12,row_ok12⟩
    (extend 11 ⟨tile_ok11,row_ok11⟩
    (extend 10 ⟨tile_ok10,row_ok10⟩
    (extend 9 ⟨tile_ok9,row_ok9⟩
    (extend 8 ⟨tile_ok8,row_ok8⟩
    (extend 7 ⟨tile_ok7,row_ok7⟩
    (extend 6 ⟨tile_ok6,row_ok6⟩
    (extend 5 ⟨tile_ok5,row_ok5⟩
    (extend 4 ⟨tile_ok4,row_ok4⟩
    (extend 3 ⟨tile_ok3,row_ok3⟩
    (extend 2 ⟨tile_ok2,row_ok2⟩
    (extend 1 ⟨tile_ok1,row_ok1⟩
    (extend 0 ⟨tile_ok0,row_ok0⟩
    start)))))))))))))))))))))))))

private theorem first50 : ValidPrefix 50 :=
  (extend 49 ⟨tile_ok49,row_ok49⟩
    (extend 48 ⟨tile_ok48,row_ok48⟩
    (extend 47 ⟨tile_ok47,row_ok47⟩
    (extend 46 ⟨tile_ok46,row_ok46⟩
    (extend 45 ⟨tile_ok45,row_ok45⟩
    (extend 44 ⟨tile_ok44,row_ok44⟩
    (extend 43 ⟨tile_ok43,row_ok43⟩
    (extend 42 ⟨tile_ok42,row_ok42⟩
    (extend 41 ⟨tile_ok41,row_ok41⟩
    (extend 40 ⟨tile_ok40,row_ok40⟩
    (extend 39 ⟨tile_ok39,row_ok39⟩
    (extend 38 ⟨tile_ok38,row_ok38⟩
    (extend 37 ⟨tile_ok37,row_ok37⟩
    (extend 36 ⟨tile_ok36,row_ok36⟩
    (extend 35 ⟨tile_ok35,row_ok35⟩
    (extend 34 ⟨tile_ok34,row_ok34⟩
    (extend 33 ⟨tile_ok33,row_ok33⟩
    (extend 32 ⟨tile_ok32,row_ok32⟩
    (extend 31 ⟨tile_ok31,row_ok31⟩
    (extend 30 ⟨tile_ok30,row_ok30⟩
    (extend 29 ⟨tile_ok29,row_ok29⟩
    (extend 28 ⟨tile_ok28,row_ok28⟩
    (extend 27 ⟨tile_ok27,row_ok27⟩
    (extend 26 ⟨tile_ok26,row_ok26⟩
    (extend 25 ⟨tile_ok25,row_ok25⟩
    first25)))))))))))))))))))))))))

private theorem first75 : ValidPrefix 75 :=
  (extend 74 ⟨tile_ok74,row_ok74⟩
    (extend 73 ⟨tile_ok73,row_ok73⟩
    (extend 72 ⟨tile_ok72,row_ok72⟩
    (extend 71 ⟨tile_ok71,row_ok71⟩
    (extend 70 ⟨tile_ok70,row_ok70⟩
    (extend 69 ⟨tile_ok69,row_ok69⟩
    (extend 68 ⟨tile_ok68,row_ok68⟩
    (extend 67 ⟨tile_ok67,row_ok67⟩
    (extend 66 ⟨tile_ok66,row_ok66⟩
    (extend 65 ⟨tile_ok65,row_ok65⟩
    (extend 64 ⟨tile_ok64,row_ok64⟩
    (extend 63 ⟨tile_ok63,row_ok63⟩
    (extend 62 ⟨tile_ok62,row_ok62⟩
    (extend 61 ⟨tile_ok61,row_ok61⟩
    (extend 60 ⟨tile_ok60,row_ok60⟩
    (extend 59 ⟨tile_ok59,row_ok59⟩
    (extend 58 ⟨tile_ok58,row_ok58⟩
    (extend 57 ⟨tile_ok57,row_ok57⟩
    (extend 56 ⟨tile_ok56,row_ok56⟩
    (extend 55 ⟨tile_ok55,row_ok55⟩
    (extend 54 ⟨tile_ok54,row_ok54⟩
    (extend 53 ⟨tile_ok53,row_ok53⟩
    (extend 52 ⟨tile_ok52,row_ok52⟩
    (extend 51 ⟨tile_ok51,row_ok51⟩
    (extend 50 ⟨tile_ok50,row_ok50⟩
    first50)))))))))))))))))))))))))

private theorem first100 : ValidPrefix 100 :=
  (extend 99 ⟨tile_ok99,row_ok99⟩
    (extend 98 ⟨tile_ok98,row_ok98⟩
    (extend 97 ⟨tile_ok97,row_ok97⟩
    (extend 96 ⟨tile_ok96,row_ok96⟩
    (extend 95 ⟨tile_ok95,row_ok95⟩
    (extend 94 ⟨tile_ok94,row_ok94⟩
    (extend 93 ⟨tile_ok93,row_ok93⟩
    (extend 92 ⟨tile_ok92,row_ok92⟩
    (extend 91 ⟨tile_ok91,row_ok91⟩
    (extend 90 ⟨tile_ok90,row_ok90⟩
    (extend 89 ⟨tile_ok89,row_ok89⟩
    (extend 88 ⟨tile_ok88,row_ok88⟩
    (extend 87 ⟨tile_ok87,row_ok87⟩
    (extend 86 ⟨tile_ok86,row_ok86⟩
    (extend 85 ⟨tile_ok85,row_ok85⟩
    (extend 84 ⟨tile_ok84,row_ok84⟩
    (extend 83 ⟨tile_ok83,row_ok83⟩
    (extend 82 ⟨tile_ok82,row_ok82⟩
    (extend 81 ⟨tile_ok81,row_ok81⟩
    (extend 80 ⟨tile_ok80,row_ok80⟩
    (extend 79 ⟨tile_ok79,row_ok79⟩
    (extend 78 ⟨tile_ok78,row_ok78⟩
    (extend 77 ⟨tile_ok77,row_ok77⟩
    (extend 76 ⟨tile_ok76,row_ok76⟩
    (extend 75 ⟨tile_ok75,row_ok75⟩
    first75)))))))))))))))))))))))))

private theorem first125 : ValidPrefix 125 :=
  (extend 124 ⟨tile_ok124,row_ok124⟩
    (extend 123 ⟨tile_ok123,row_ok123⟩
    (extend 122 ⟨tile_ok122,row_ok122⟩
    (extend 121 ⟨tile_ok121,row_ok121⟩
    (extend 120 ⟨tile_ok120,row_ok120⟩
    (extend 119 ⟨tile_ok119,row_ok119⟩
    (extend 118 ⟨tile_ok118,row_ok118⟩
    (extend 117 ⟨tile_ok117,row_ok117⟩
    (extend 116 ⟨tile_ok116,row_ok116⟩
    (extend 115 ⟨tile_ok115,row_ok115⟩
    (extend 114 ⟨tile_ok114,row_ok114⟩
    (extend 113 ⟨tile_ok113,row_ok113⟩
    (extend 112 ⟨tile_ok112,row_ok112⟩
    (extend 111 ⟨tile_ok111,row_ok111⟩
    (extend 110 ⟨tile_ok110,row_ok110⟩
    (extend 109 ⟨tile_ok109,row_ok109⟩
    (extend 108 ⟨tile_ok108,row_ok108⟩
    (extend 107 ⟨tile_ok107,row_ok107⟩
    (extend 106 ⟨tile_ok106,row_ok106⟩
    (extend 105 ⟨tile_ok105,row_ok105⟩
    (extend 104 ⟨tile_ok104,row_ok104⟩
    (extend 103 ⟨tile_ok103,row_ok103⟩
    (extend 102 ⟨tile_ok102,row_ok102⟩
    (extend 101 ⟨tile_ok101,row_ok101⟩
    (extend 100 ⟨tile_ok100,row_ok100⟩
    first100)))))))))))))))))))))))))

private theorem first150 : ValidPrefix 150 :=
  (extend 149 ⟨tile_ok149,row_ok149⟩
    (extend 148 ⟨tile_ok148,row_ok148⟩
    (extend 147 ⟨tile_ok147,row_ok147⟩
    (extend 146 ⟨tile_ok146,row_ok146⟩
    (extend 145 ⟨tile_ok145,row_ok145⟩
    (extend 144 ⟨tile_ok144,row_ok144⟩
    (extend 143 ⟨tile_ok143,row_ok143⟩
    (extend 142 ⟨tile_ok142,row_ok142⟩
    (extend 141 ⟨tile_ok141,row_ok141⟩
    (extend 140 ⟨tile_ok140,row_ok140⟩
    (extend 139 ⟨tile_ok139,row_ok139⟩
    (extend 138 ⟨tile_ok138,row_ok138⟩
    (extend 137 ⟨tile_ok137,row_ok137⟩
    (extend 136 ⟨tile_ok136,row_ok136⟩
    (extend 135 ⟨tile_ok135,row_ok135⟩
    (extend 134 ⟨tile_ok134,row_ok134⟩
    (extend 133 ⟨tile_ok133,row_ok133⟩
    (extend 132 ⟨tile_ok132,row_ok132⟩
    (extend 131 ⟨tile_ok131,row_ok131⟩
    (extend 130 ⟨tile_ok130,row_ok130⟩
    (extend 129 ⟨tile_ok129,row_ok129⟩
    (extend 128 ⟨tile_ok128,row_ok128⟩
    (extend 127 ⟨tile_ok127,row_ok127⟩
    (extend 126 ⟨tile_ok126,row_ok126⟩
    (extend 125 ⟨tile_ok125,row_ok125⟩
    first125)))))))))))))))))))))))))

theorem valid : sheet.Valid :=
  ⟨fun i h => (first150 i h).1,fun i h => (first150 i h).2⟩

theorem frontier {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    Listed sheet q t u ∨ Listed sheet (mirror t) (mirror q) (jump (mirror u) 1) :=
  Mesh.frontier h hs valid cover_ok

end ElevenPilot.Front233
