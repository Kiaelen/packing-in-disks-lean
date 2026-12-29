module
public import ShortOrdinary
public import ShortRun48
public import ShortRun49
public import ShortRun50
public import ShortRun51
public import ShortRun52
public import ShortRun53
public import ShortRun54
public import ShortRun62
public import ShortRun68
public import ShortRun84
public import ShortRun85
public import ShortRun86
public import ShortRun87
public import ShortRun92
@[expose] public section

/-! ## Regularity at the endpoints of the two-outer band -/
namespace ElevenPilot.Short
open Real Twelve StarterPanel Front233
set_option maxHeartbeats 35000000
set_option maxRecDepth 16384

private theorem first25 : Prefix 25 :=
  (extend 24 row24
    (extend 23 row23
    (extend 22 row22
    (extend 21 row21
    (extend 20 row20
    (extend 19 row19
    (extend 18 row18
    (extend 17 row17
    (extend 16 row16
    (extend 15 row15
    (extend 14 row14
    (extend 13 row13
    (extend 12 row12
    (extend 11 row11
    (extend 10 row10
    (extend 9 row9
    (extend 8 row8
    (extend 7 row7
    (extend 6 row6
    (extend 5 row5
    (extend 4 row4
    (extend 3 row3
    (extend 2 row2
    (extend 1 row1
    (extend 0 row0
    start)))))))))))))))))))))))))

private theorem first50 : Prefix 50 :=
  (extend 49 row49
    (extend 48 row48
    (extend 47 row47
    (extend 46 row46
    (extend 45 row45
    (extend 44 row44
    (extend 43 row43
    (extend 42 row42
    (extend 41 row41
    (extend 40 row40
    (extend 39 row39
    (extend 38 row38
    (extend 37 row37
    (extend 36 row36
    (extend 35 row35
    (extend 34 row34
    (extend 33 row33
    (extend 32 row32
    (extend 31 row31
    (extend 30 row30
    (extend 29 row29
    (extend 28 row28
    (extend 27 row27
    (extend 26 row26
    (extend 25 row25
    first25)))))))))))))))))))))))))

private theorem first75 : Prefix 75 :=
  (extend 74 row74
    (extend 73 row73
    (extend 72 row72
    (extend 71 row71
    (extend 70 row70
    (extend 69 row69
    (extend 68 row68
    (extend 67 row67
    (extend 66 row66
    (extend 65 row65
    (extend 64 row64
    (extend 63 row63
    (extend 62 row62
    (extend 61 row61
    (extend 60 row60
    (extend 59 row59
    (extend 58 row58
    (extend 57 row57
    (extend 56 row56
    (extend 55 row55
    (extend 54 row54
    (extend 53 row53
    (extend 52 row52
    (extend 51 row51
    (extend 50 row50
    first50)))))))))))))))))))))))))

private theorem first100 : Prefix 100 :=
  (extend 99 row99
    (extend 98 row98
    (extend 97 row97
    (extend 96 row96
    (extend 95 row95
    (extend 94 row94
    (extend 93 row93
    (extend 92 row92
    (extend 91 row91
    (extend 90 row90
    (extend 89 row89
    (extend 88 row88
    (extend 87 row87
    (extend 86 row86
    (extend 85 row85
    (extend 84 row84
    (extend 83 row83
    (extend 82 row82
    (extend 81 row81
    (extend 80 row80
    (extend 79 row79
    (extend 78 row78
    (extend 77 row77
    (extend 76 row76
    (extend 75 row75
    first75)))))))))))))))))))))))))

private theorem first125 : Prefix 125 :=
  (extend 124 row124
    (extend 123 row123
    (extend 122 row122
    (extend 121 row121
    (extend 120 row120
    (extend 119 row119
    (extend 118 row118
    (extend 117 row117
    (extend 116 row116
    (extend 115 row115
    (extend 114 row114
    (extend 113 row113
    (extend 112 row112
    (extend 111 row111
    (extend 110 row110
    (extend 109 row109
    (extend 108 row108
    (extend 107 row107
    (extend 106 row106
    (extend 105 row105
    (extend 104 row104
    (extend 103 row103
    (extend 102 row102
    (extend 101 row101
    (extend 100 row100
    first100)))))))))))))))))))))))))

private theorem first150 : Prefix 150 :=
  (extend 149 row149
    (extend 148 row148
    (extend 147 row147
    (extend 146 row146
    (extend 145 row145
    (extend 144 row144
    (extend 143 row143
    (extend 142 row142
    (extend 141 row141
    (extend 140 row140
    (extend 139 row139
    (extend 138 row138
    (extend 137 row137
    (extend 136 row136
    (extend 135 row135
    (extend 134 row134
    (extend 133 row133
    (extend 132 row132
    (extend 131 row131
    (extend 130 row130
    (extend 129 row129
    (extend 128 row128
    (extend 127 row127
    (extend 126 row126
    (extend 125 row125
    first125)))))))))))))))))))))))))

theorem regular {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c : Bool, Pressure.Tight (Pressure.face q b) ∧
      Pressure.Tight (Pressure.face (mirror t) c) ∧
      |t.θ-q.θ+Pressure.axis b+Pressure.axis c-π| ≤ π/4 :=
  of_prefix first150 h hs

theorem paid {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) (p : ℤ) :
    Pressure.Charged p q t (π+2*Pressure.rate) := by
  obtain ⟨_,_,hq,ht,ha⟩ := regular h hs
  exact Pressure.charged p h.cycle.1.separated hq ht ha

end ElevenPilot.Short
