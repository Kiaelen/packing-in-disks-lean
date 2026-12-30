module
public import ClearingSweep
@[expose] public section
set_option Elab.async false
namespace ElevenPilot.Clearing.Ring
noncomputable section
set_option maxHeartbeats 600000000
set_option maxRecDepth 8192
set_option maxErrors 3
private theorem barrier1 : Claim empty 360000 (⟨342000,-550000,-1466077,657010,0,-824669⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier2 : Claim empty 360000 (⟨342000,0,-1466077,657010,550000,-1145373⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-884) (-1529)) (Film.hit (-862) (-1529))) (Film.hit (-841) (-1529))) (Film.cut (Film.hit (-797) (-1529)) (Film.hit (-752) (-1529)))) (Film.cut (Film.hit (-706) (-1529)) (Film.hit (-611) (-1529)))) (Film.cut (Film.hit (-513) (-1529)) (Film.hit (-308) (-1529)))) (Film.cut (Film.hit (-94) (-1529)) (Film.hit (184) (-1529))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier3 : Claim empty 360000 (⟨342000,0,-1145373,657010,275000,-824669⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier4 : Claim empty 360000 (⟨342000,275000,-1145373,657010,550000,-985021⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier5 : Claim empty 360000 (⟨342000,275000,-985021,657010,550000,-824669⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier6 : Claim empty 360000 (⟨342000,275000,-1145373,657010,550000,-824669⟩) :=
  divide 2 barrier4 barrier5
private theorem barrier7 : Claim empty 360000 (⟨342000,0,-1145373,657010,550000,-824669⟩) :=
  divide 1 barrier3 barrier6
private theorem barrier8 : Claim empty 360000 (⟨342000,0,-1466077,657010,550000,-824669⟩) :=
  divide 2 barrier2 barrier7
private theorem barrier9 : Claim empty 360000 (⟨342000,-550000,-1466077,657010,550000,-824669⟩) :=
  divide 1 barrier1 barrier8
private theorem barrier10 : Claim empty 360000 (⟨342000,-550000,-824669,657010,0,-503965⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier11 : Claim empty 360000 (⟨342000,-550000,-503965,657010,-275000,-183260⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-884) (726)) (Film.hit (-797) (726))) (Film.cut (Film.hit (-706) (726)) (Film.hit (-611) (726)))) (Film.cut (Film.hit (-513) (726)) (Film.hit (-308) (726)))) (Film.cut (Film.hit (-94) (726)) (Film.hit (184) (726)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (-884) (1027)) (Film.hit (-706) (1027))) (Film.hit (-513) (1027))) (Film.hit (-94) (1027))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-706) (726))) (Film.hit (-513) (726))) (Film.hit (-94) (726)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-706) (726))) (Film.cut (Film.hit (-513) (726)) (Film.hit (-308) (726)))) (Film.hit (-94) (726))))))))) (by decide +kernel)
private theorem barrier12 : Claim empty 360000 (⟨342000,-275000,-503965,499505,0,-343613⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier13 : Claim empty 360000 (⟨499505,-275000,-503965,657010,-137500,-343613⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-706) (557))) (Film.cut (Film.hit (-513) (557)) (Film.hit (-308) (557)))) (Film.cut (Film.hit (-94) (557)) (Film.hit (184) (557)))))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-513) (378)) (Film.cut (Film.hit (-308) (378)) (Film.hit (-202) (378))))) (Film.cut (Film.hit (-94) (378)) (Film.hit (0) (0)))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-562) (557)) (Film.hit (-538) (557)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-513) (557)) (Film.hit (-463) (557))) (Film.hit (-411) (557))) (Film.hit (-308) (557)))) (Film.cut (Film.hit (-94) (557)) (Film.hit (184) (557)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-513) (378)) (Film.cut (Film.hit (-308) (378)) (Film.hit (-202) (378))))) (Film.cut (Film.hit (-94) (378)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-360) (378)))) (Film.cut (Film.hit (-308) (378)) (Film.hit (-202) (378))))) (Film.cut (Film.hit (-94) (378)) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier14 : Claim empty 360000 (⟨499505,-137500,-503965,578257,0,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier15 : Claim empty 360000 (⟨578257,-137500,-503965,657010,-68750,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-202) (285))))) (Film.cut (Film.hit (-94) (285)) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-175) (191))) (Film.hit (-148) (191)))))) (Film.cut (Film.cut (Film.hit (-94) (191)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier16 : Claim empty 360000 (⟨578257,-68750,-503965,657010,0,-463877⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier17 : Claim empty 360000 (⟨578257,-68750,-463877,617633,0,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier18 : Claim empty 360000 (⟨617633,-68750,-463877,657010,-34375,-443833⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier19 : Claim empty 360000 (⟨617633,-68750,-443833,637321,-34375,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier20 : Claim empty 360000 (⟨637321,-68750,-443833,657010,-51563,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (143)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-148) (169)))))) (Film.cut (Film.cut (Film.hit (-94) (169)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-135) (145))) (Film.hit (-121) (145))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (145)) (Film.hit (-40) (145))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-121) (143))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (143)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier21 : Claim empty 360000 (⟨637321,-51563,-443833,657010,-34375,-433811⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (119)) (Film.hit (-40) (119))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier22 : Claim empty 360000 (⟨637321,-51563,-433811,647165,-42969,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-121) (133))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (133)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier23 : Claim empty 360000 (⟨637321,-42969,-433811,647165,-34375,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier24 : Claim empty 360000 (⟨637321,-51563,-433811,647165,-34375,-423789⟩) :=
  divide 1 barrier22 barrier23
private theorem barrier25 : Claim empty 360000 (⟨647165,-51563,-433811,657010,-34375,-423789⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (-40) (95))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier26 : Claim empty 360000 (⟨637321,-51563,-433811,657010,-34375,-423789⟩) :=
  divide 0 barrier24 barrier25
private theorem barrier27 : Claim empty 360000 (⟨637321,-51563,-443833,657010,-34375,-423789⟩) :=
  divide 2 barrier21 barrier26
private theorem barrier28 : Claim empty 360000 (⟨637321,-68750,-443833,657010,-34375,-423789⟩) :=
  divide 1 barrier20 barrier27
private theorem barrier29 : Claim empty 360000 (⟨617633,-68750,-443833,657010,-34375,-423789⟩) :=
  divide 0 barrier19 barrier28
private theorem barrier30 : Claim empty 360000 (⟨617633,-68750,-463877,657010,-34375,-423789⟩) :=
  divide 2 barrier18 barrier29
private theorem barrier31 : Claim empty 360000 (⟨617633,-34375,-463877,657010,0,-443833⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))))) (by decide +kernel)
private theorem barrier32 : Claim empty 360000 (⟨617633,-34375,-443833,637321,0,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier33 : Claim empty 360000 (⟨637321,-34375,-443833,647165,-17188,-433811⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier34 : Claim empty 360000 (⟨647165,-34375,-443833,657010,-25782,-433811⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier35 : Claim empty 360000 (⟨647165,-25782,-443833,657010,-17188,-433811⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier36 : Claim empty 360000 (⟨647165,-34375,-443833,657010,-17188,-433811⟩) :=
  divide 1 barrier34 barrier35
private theorem barrier37 : Claim empty 360000 (⟨637321,-34375,-443833,657010,-17188,-433811⟩) :=
  divide 0 barrier33 barrier36
private theorem barrier38 : Claim empty 360000 (⟨637321,-34375,-433811,647165,-25782,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier39 : Claim empty 360000 (⟨637321,-25782,-433811,647165,-17188,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier40 : Claim empty 360000 (⟨637321,-34375,-433811,647165,-17188,-423789⟩) :=
  divide 1 barrier38 barrier39
private theorem barrier41 : Claim empty 360000 (⟨647165,-34375,-433811,657010,-17188,-423789⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier42 : Claim empty 360000 (⟨637321,-34375,-433811,657010,-17188,-423789⟩) :=
  divide 0 barrier40 barrier41
private theorem barrier43 : Claim empty 360000 (⟨637321,-34375,-443833,657010,-17188,-423789⟩) :=
  divide 2 barrier37 barrier42
private theorem barrier44 : Claim empty 360000 (⟨637321,-17188,-443833,647165,0,-433811⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier45 : Claim empty 360000 (⟨647165,-17188,-443833,657010,-8594,-433811⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier46 : Claim empty 360000 (⟨647165,-8594,-443833,657010,0,-433811⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier47 : Claim empty 360000 (⟨647165,-17188,-443833,657010,0,-433811⟩) :=
  divide 1 barrier45 barrier46
private theorem barrier48 : Claim empty 360000 (⟨637321,-17188,-443833,657010,0,-433811⟩) :=
  divide 0 barrier44 barrier47
private theorem barrier49 : Claim empty 360000 (⟨637321,-17188,-433811,647165,-8594,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier50 : Claim empty 360000 (⟨637321,-8594,-433811,647165,0,-428800⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier51 : Claim empty 360000 (⟨637321,-8594,-428800,642243,0,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier52 : Claim empty 360000 (⟨642243,-8594,-428800,647165,-4297,-426295⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier53 : Claim empty 360000 (⟨642243,-8594,-426295,647165,-4297,-423789⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier54 : Claim empty 360000 (⟨642243,-8594,-428800,647165,-4297,-423789⟩) :=
  divide 2 barrier52 barrier53
private theorem barrier55 : Claim empty 360000 (⟨642243,-4297,-428800,647165,0,-423789⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier56 : Claim empty 360000 (⟨642243,-8594,-428800,647165,0,-423789⟩) :=
  divide 1 barrier54 barrier55
private theorem barrier57 : Claim empty 360000 (⟨637321,-8594,-428800,647165,0,-423789⟩) :=
  divide 0 barrier51 barrier56
private theorem barrier58 : Claim empty 360000 (⟨637321,-8594,-433811,647165,0,-423789⟩) :=
  divide 2 barrier50 barrier57
private theorem barrier59 : Claim empty 360000 (⟨637321,-17188,-433811,647165,0,-423789⟩) :=
  divide 1 barrier49 barrier58
private theorem barrier60 : Claim empty 360000 (⟨647165,-17188,-433811,657010,0,-423789⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier61 : Claim empty 360000 (⟨637321,-17188,-433811,657010,0,-423789⟩) :=
  divide 0 barrier59 barrier60
private theorem barrier62 : Claim empty 360000 (⟨637321,-17188,-443833,657010,0,-423789⟩) :=
  divide 2 barrier48 barrier61
private theorem barrier63 : Claim empty 360000 (⟨637321,-34375,-443833,657010,0,-423789⟩) :=
  divide 1 barrier43 barrier62
private theorem barrier64 : Claim empty 360000 (⟨617633,-34375,-443833,657010,0,-423789⟩) :=
  divide 0 barrier32 barrier63
private theorem barrier65 : Claim empty 360000 (⟨617633,-34375,-463877,657010,0,-423789⟩) :=
  divide 2 barrier31 barrier64
private theorem barrier66 : Claim empty 360000 (⟨617633,-68750,-463877,657010,0,-423789⟩) :=
  divide 1 barrier30 barrier65
private theorem barrier67 : Claim empty 360000 (⟨578257,-68750,-463877,657010,0,-423789⟩) :=
  divide 0 barrier17 barrier66
private theorem barrier68 : Claim empty 360000 (⟨578257,-68750,-503965,657010,0,-423789⟩) :=
  divide 2 barrier16 barrier67
private theorem barrier69 : Claim empty 360000 (⟨578257,-137500,-503965,657010,0,-423789⟩) :=
  divide 1 barrier15 barrier68
private theorem barrier70 : Claim empty 360000 (⟨499505,-137500,-503965,657010,0,-423789⟩) :=
  divide 0 barrier14 barrier69
private theorem barrier71 : Claim empty 360000 (⟨499505,-137500,-423789,578257,0,-343613⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier72 : Claim empty 360000 (⟨578257,-137500,-423789,617633,-68750,-383701⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier73 : Claim empty 360000 (⟨617633,-137500,-423789,657010,-103125,-383701⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-202) (285))))) (Film.cut (Film.hit (-94) (285)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-411) (342))) (Film.cut (Film.cut (Film.hit (-308) (342)) (Film.hit (-255) (342))) (Film.hit (-202) (342))))) (Film.cut (Film.hit (-94) (342)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-255) (294))) (Film.hit (-202) (294))))) (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-255) (294))) (Film.hit (-202) (294))))) (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-202) (285))))) (Film.cut (Film.hit (-94) (285)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier74 : Claim empty 360000 (⟨617633,-103125,-423789,657010,-68750,-403745⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-175) (191))) (Film.hit (-148) (191)))))) (Film.cut (Film.cut (Film.hit (-94) (191)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier75 : Claim empty 360000 (⟨617633,-103125,-403745,637321,-85938,-383701⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-241) (245)) (Film.hit (-235) (245)))) (Film.hit (-228) (245)))) (Film.cut (Film.hit (-202) (245)) (Film.hit (-148) (245)))))) (Film.cut (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-255) (269)) (Film.hit (-228) (269)))) (Film.hit (-202) (269))))) (Film.cut (Film.hit (-94) (269)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-241) (245)) (Film.hit (-235) (245)))) (Film.cut (Film.hit (-228) (245)) (Film.hit (-215) (245))))) (Film.cut (Film.hit (-202) (245)) (Film.hit (-148) (245)))))) (Film.cut (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-228) (245)))) (Film.cut (Film.hit (-202) (245)) (Film.hit (0) (0)))))) (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier76 : Claim empty 360000 (⟨617633,-85938,-403745,637321,-68750,-393723⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-215) (221))))) (Film.cut (Film.cut (Film.hit (-202) (221)) (Film.hit (-175) (221))) (Film.hit (-148) (221)))))) (Film.cut (Film.cut (Film.hit (-94) (221)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (-202) (209)) (Film.hit (0) (0))) (Film.hit (-148) (209)))))) (Film.cut (Film.cut (Film.hit (-94) (209)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (-148) (197)))))) (Film.cut (Film.cut (Film.hit (-94) (197)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))))) (by decide +kernel)
private theorem barrier77 : Claim empty 360000 (⟨617633,-85938,-393723,637321,-68750,-383701⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-215) (221))))) (Film.cut (Film.cut (Film.hit (-202) (221)) (Film.hit (0) (0))) (Film.hit (-148) (221)))))) (Film.cut (Film.cut (Film.hit (-94) (221)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (221)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (197)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (197)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier78 : Claim empty 360000 (⟨617633,-85938,-403745,637321,-68750,-383701⟩) :=
  divide 2 barrier76 barrier77
private theorem barrier79 : Claim empty 360000 (⟨617633,-103125,-403745,637321,-68750,-383701⟩) :=
  divide 1 barrier75 barrier78
private theorem barrier80 : Claim empty 360000 (⟨637321,-103125,-403745,657010,-68750,-383701⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-188) (191))) (Film.hit (-175) (191))) (Film.hit (-148) (191)))))) (Film.cut (Film.cut (Film.hit (-94) (191)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier81 : Claim empty 360000 (⟨617633,-103125,-403745,657010,-68750,-383701⟩) :=
  divide 0 barrier79 barrier80
private theorem barrier82 : Claim empty 360000 (⟨617633,-103125,-423789,657010,-68750,-383701⟩) :=
  divide 2 barrier74 barrier81
private theorem barrier83 : Claim empty 360000 (⟨617633,-137500,-423789,657010,-68750,-383701⟩) :=
  divide 1 barrier73 barrier82
private theorem barrier84 : Claim empty 360000 (⟨578257,-137500,-423789,657010,-68750,-383701⟩) :=
  divide 0 barrier72 barrier83
private theorem barrier85 : Claim empty 360000 (⟨578257,-137500,-383701,617633,-68750,-343613⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier86 : Claim empty 360000 (⟨617633,-137500,-383701,657010,-103125,-343613⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-334) (342))))) (Film.cut (Film.cut (Film.hit (-308) (342)) (Film.hit (-255) (342))) (Film.hit (-202) (342))))) (Film.cut (Film.hit (-94) (342)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-255) (294))) (Film.hit (-202) (294))))) (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-255) (294))) (Film.hit (-202) (294))))) (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-202) (285))))) (Film.cut (Film.hit (-94) (285)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-334) (342))))) (Film.cut (Film.cut (Film.hit (-308) (342)) (Film.hit (-255) (342))) (Film.hit (-202) (342))))) (Film.cut (Film.hit (-94) (342)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (-202) (294))))) (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (294)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (-94) (285)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier87 : Claim empty 360000 (⟨617633,-103125,-383701,637321,-85938,-363657⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-255) (269)) (Film.hit (-228) (269)))) (Film.hit (-202) (269))))) (Film.cut (Film.hit (-94) (269)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (-202) (245)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (245)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier88 : Claim empty 360000 (⟨617633,-85938,-383701,637321,-68750,-363657⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (221)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (-94) (221)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier89 : Claim empty 360000 (⟨617633,-103125,-383701,637321,-68750,-363657⟩) :=
  divide 1 barrier87 barrier88
private theorem barrier90 : Claim empty 360000 (⟨637321,-103125,-383701,657010,-68750,-363657⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier91 : Claim empty 360000 (⟨617633,-103125,-383701,657010,-68750,-363657⟩) :=
  divide 0 barrier89 barrier90
private theorem barrier92 : Claim empty 360000 (⟨617633,-103125,-363657,657010,-68750,-343613⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier93 : Claim empty 360000 (⟨617633,-103125,-383701,657010,-68750,-343613⟩) :=
  divide 2 barrier91 barrier92
private theorem barrier94 : Claim empty 360000 (⟨617633,-137500,-383701,657010,-68750,-343613⟩) :=
  divide 1 barrier86 barrier93
private theorem barrier95 : Claim empty 360000 (⟨578257,-137500,-383701,657010,-68750,-343613⟩) :=
  divide 0 barrier85 barrier94
private theorem barrier96 : Claim empty 360000 (⟨578257,-137500,-423789,657010,-68750,-343613⟩) :=
  divide 2 barrier84 barrier95
private theorem barrier97 : Claim empty 360000 (⟨578257,-68750,-423789,617633,0,-383701⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier98 : Claim empty 360000 (⟨617633,-68750,-423789,637321,-34375,-403745⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier99 : Claim empty 360000 (⟨637321,-68750,-423789,647165,-60157,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-148) (169)))))) (Film.cut (Film.cut (Film.hit (-94) (169)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-175) (183)) (Film.hit (-161) (183)))) (Film.hit (-148) (183)))))) (Film.cut (Film.cut (Film.hit (-94) (183)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-161) (171)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (-121) (171))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-148) (169)))))) (Film.cut (Film.cut (Film.hit (-94) (169)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier100 : Claim empty 360000 (⟨637321,-60157,-423789,647165,-51563,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-135) (145))) (Film.hit (-121) (145))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (145)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier101 : Claim empty 360000 (⟨637321,-60157,-418778,642243,-55860,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-155) (159))))) (Film.cut (Film.cut (Film.hit (-148) (159)) (Film.hit (-135) (159))) (Film.hit (-121) (159))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier102 : Claim empty 360000 (⟨637321,-55860,-418778,642243,-51563,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (-148) (152)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (152)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (152)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (146)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (146)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier103 : Claim empty 360000 (⟨637321,-60157,-418778,642243,-51563,-413767⟩) :=
  divide 1 barrier101 barrier102
private theorem barrier104 : Claim empty 360000 (⟨642243,-60157,-418778,647165,-51563,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (-121) (145))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (145)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier105 : Claim empty 360000 (⟨637321,-60157,-418778,647165,-51563,-413767⟩) :=
  divide 0 barrier103 barrier104
private theorem barrier106 : Claim empty 360000 (⟨637321,-60157,-423789,647165,-51563,-413767⟩) :=
  divide 2 barrier100 barrier105
private theorem barrier107 : Claim empty 360000 (⟨637321,-68750,-423789,647165,-51563,-413767⟩) :=
  divide 1 barrier99 barrier106
private theorem barrier108 : Claim empty 360000 (⟨647165,-68750,-423789,657010,-51563,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (143)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier109 : Claim empty 360000 (⟨637321,-68750,-423789,657010,-51563,-413767⟩) :=
  divide 0 barrier107 barrier108
private theorem barrier110 : Claim empty 360000 (⟨637321,-68750,-413767,642243,-60157,-408756⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-175) (183)) (Film.hit (-161) (183)))) (Film.hit (-148) (183)))))) (Film.cut (Film.cut (Film.hit (-94) (183)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-161) (171)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (-175) (177)) (Film.hit (-168) (177))) (Film.hit (-161) (177)))) (Film.cut (Film.hit (-148) (177)) (Film.hit (-121) (177))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (177)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-161) (171)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier111 : Claim empty 360000 (⟨642243,-68750,-413767,647165,-60157,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-148) (169)))))) (Film.cut (Film.cut (Film.hit (-94) (169)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier112 : Claim empty 360000 (⟨637321,-68750,-413767,647165,-60157,-408756⟩) :=
  divide 0 barrier110 barrier111
private theorem barrier113 : Claim empty 360000 (⟨637321,-68750,-408756,642243,-64454,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (-175) (183)) (Film.hit (-161) (183)))) (Film.hit (-148) (183)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (183)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier114 : Claim empty 360000 (⟨637321,-64454,-408756,642243,-60157,-403745⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (-175) (177)) (Film.hit (-168) (177))) (Film.hit (-161) (177)))) (Film.cut (Film.hit (-148) (177)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (177)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.hit (-148) (171)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (171)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier115 : Claim empty 360000 (⟨637321,-68750,-408756,642243,-60157,-403745⟩) :=
  divide 1 barrier113 barrier114
private theorem barrier116 : Claim empty 360000 (⟨642243,-68750,-408756,647165,-60157,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-148) (169)))))) (Film.cut (Film.cut (Film.hit (-94) (169)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier117 : Claim empty 360000 (⟨637321,-68750,-408756,647165,-60157,-403745⟩) :=
  divide 0 barrier115 barrier116
private theorem barrier118 : Claim empty 360000 (⟨637321,-68750,-413767,647165,-60157,-403745⟩) :=
  divide 2 barrier112 barrier117
private theorem barrier119 : Claim empty 360000 (⟨637321,-60157,-413767,642243,-55860,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (-148) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier120 : Claim empty 360000 (⟨637321,-60157,-411262,642243,-55860,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (165)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier121 : Claim empty 360000 (⟨637321,-60157,-413767,642243,-55860,-408756⟩) :=
  divide 2 barrier119 barrier120
private theorem barrier122 : Claim empty 360000 (⟨637321,-55860,-413767,642243,-51563,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (146)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier123 : Claim empty 360000 (⟨637321,-55860,-411262,642243,-51563,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (153)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (147)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (146)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier124 : Claim empty 360000 (⟨637321,-55860,-413767,642243,-51563,-408756⟩) :=
  divide 2 barrier122 barrier123
private theorem barrier125 : Claim empty 360000 (⟨637321,-60157,-413767,642243,-51563,-408756⟩) :=
  divide 1 barrier121 barrier124
private theorem barrier126 : Claim empty 360000 (⟨642243,-60157,-413767,647165,-51563,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier127 : Claim empty 360000 (⟨637321,-60157,-413767,647165,-51563,-408756⟩) :=
  divide 0 barrier125 barrier126
private theorem barrier128 : Claim empty 360000 (⟨637321,-60157,-408756,639782,-55860,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (165)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (159)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier129 : Claim empty 360000 (⟨639782,-60157,-408756,642243,-55860,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier130 : Claim empty 360000 (⟨637321,-60157,-408756,642243,-55860,-406251⟩) :=
  divide 0 barrier128 barrier129
private theorem barrier131 : Claim empty 360000 (⟨637321,-60157,-406251,642243,-55860,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier132 : Claim empty 360000 (⟨637321,-60157,-408756,642243,-55860,-403745⟩) :=
  divide 2 barrier130 barrier131
private theorem barrier133 : Claim empty 360000 (⟨637321,-55860,-408756,639782,-51563,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (153)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (147)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier134 : Claim empty 360000 (⟨639782,-55860,-408756,642243,-51563,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier135 : Claim empty 360000 (⟨637321,-55860,-408756,642243,-51563,-406251⟩) :=
  divide 0 barrier133 barrier134
private theorem barrier136 : Claim empty 360000 (⟨637321,-55860,-406251,642243,-51563,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier137 : Claim empty 360000 (⟨637321,-55860,-408756,642243,-51563,-403745⟩) :=
  divide 2 barrier135 barrier136
private theorem barrier138 : Claim empty 360000 (⟨637321,-60157,-408756,642243,-51563,-403745⟩) :=
  divide 1 barrier132 barrier137
private theorem barrier139 : Claim empty 360000 (⟨642243,-60157,-408756,647165,-51563,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier140 : Claim empty 360000 (⟨637321,-60157,-408756,647165,-51563,-403745⟩) :=
  divide 0 barrier138 barrier139
private theorem barrier141 : Claim empty 360000 (⟨637321,-60157,-413767,647165,-51563,-403745⟩) :=
  divide 2 barrier127 barrier140
private theorem barrier142 : Claim empty 360000 (⟨637321,-68750,-413767,647165,-51563,-403745⟩) :=
  divide 1 barrier118 barrier141
private theorem barrier143 : Claim empty 360000 (⟨647165,-68750,-413767,657010,-51563,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (143)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier144 : Claim empty 360000 (⟨637321,-68750,-413767,657010,-51563,-403745⟩) :=
  divide 0 barrier142 barrier143
private theorem barrier145 : Claim empty 360000 (⟨637321,-68750,-423789,657010,-51563,-403745⟩) :=
  divide 2 barrier109 barrier144
private theorem barrier146 : Claim empty 360000 (⟨637321,-51563,-423789,642243,-42969,-418778⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier147 : Claim empty 360000 (⟨642243,-51563,-423789,647165,-47266,-418778⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-121) (133))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (133)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-135) (140))) (Film.hit (-121) (140))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (140)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (134)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (133)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier148 : Claim empty 360000 (⟨642243,-47266,-423789,647165,-42969,-418778⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier149 : Claim empty 360000 (⟨642243,-51563,-423789,647165,-42969,-418778⟩) :=
  divide 1 barrier147 barrier148
private theorem barrier150 : Claim empty 360000 (⟨637321,-51563,-423789,647165,-42969,-418778⟩) :=
  divide 0 barrier146 barrier149
private theorem barrier151 : Claim empty 360000 (⟨637321,-51563,-418778,642243,-47266,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (140)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-94) (140)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier152 : Claim empty 360000 (⟨637321,-47266,-418778,642243,-42969,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier153 : Claim empty 360000 (⟨637321,-51563,-418778,642243,-42969,-413767⟩) :=
  divide 1 barrier151 barrier152
private theorem barrier154 : Claim empty 360000 (⟨642243,-51563,-418778,647165,-42969,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier155 : Claim empty 360000 (⟨637321,-51563,-418778,647165,-42969,-413767⟩) :=
  divide 0 barrier153 barrier154
private theorem barrier156 : Claim empty 360000 (⟨637321,-51563,-423789,647165,-42969,-413767⟩) :=
  divide 2 barrier150 barrier155
private theorem barrier157 : Claim empty 360000 (⟨637321,-42969,-423789,642243,-34375,-418778⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier158 : Claim empty 360000 (⟨642243,-42969,-423789,647165,-38672,-418778⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier159 : Claim empty 360000 (⟨642243,-38672,-423789,647165,-34375,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier160 : Claim empty 360000 (⟨642243,-38672,-421284,647165,-34375,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier161 : Claim empty 360000 (⟨642243,-38672,-423789,647165,-34375,-418778⟩) :=
  divide 2 barrier159 barrier160
private theorem barrier162 : Claim empty 360000 (⟨642243,-42969,-423789,647165,-34375,-418778⟩) :=
  divide 1 barrier158 barrier161
private theorem barrier163 : Claim empty 360000 (⟨637321,-42969,-423789,647165,-34375,-418778⟩) :=
  divide 0 barrier157 barrier162
private theorem barrier164 : Claim empty 360000 (⟨637321,-42969,-418778,642243,-38672,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier165 : Claim empty 360000 (⟨637321,-38672,-418778,642243,-34375,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier166 : Claim empty 360000 (⟨637321,-42969,-418778,642243,-34375,-413767⟩) :=
  divide 1 barrier164 barrier165
private theorem barrier167 : Claim empty 360000 (⟨642243,-42969,-418778,647165,-34375,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier168 : Claim empty 360000 (⟨637321,-42969,-418778,647165,-34375,-413767⟩) :=
  divide 0 barrier166 barrier167
private theorem barrier169 : Claim empty 360000 (⟨637321,-42969,-423789,647165,-34375,-413767⟩) :=
  divide 2 barrier163 barrier168
private theorem barrier170 : Claim empty 360000 (⟨637321,-51563,-423789,647165,-34375,-413767⟩) :=
  divide 1 barrier156 barrier169
private theorem barrier171 : Claim empty 360000 (⟨647165,-51563,-423789,657010,-34375,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier172 : Claim empty 360000 (⟨637321,-51563,-423789,657010,-34375,-413767⟩) :=
  divide 0 barrier170 barrier171
private theorem barrier173 : Claim empty 360000 (⟨637321,-51563,-413767,642243,-47266,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier174 : Claim empty 360000 (⟨637321,-51563,-411262,642243,-47266,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier175 : Claim empty 360000 (⟨637321,-51563,-413767,642243,-47266,-408756⟩) :=
  divide 2 barrier173 barrier174
private theorem barrier176 : Claim empty 360000 (⟨637321,-47266,-413767,642243,-42969,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier177 : Claim empty 360000 (⟨637321,-47266,-411262,642243,-42969,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier178 : Claim empty 360000 (⟨637321,-47266,-413767,642243,-42969,-408756⟩) :=
  divide 2 barrier176 barrier177
private theorem barrier179 : Claim empty 360000 (⟨637321,-51563,-413767,642243,-42969,-408756⟩) :=
  divide 1 barrier175 barrier178
private theorem barrier180 : Claim empty 360000 (⟨642243,-51563,-413767,647165,-42969,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier181 : Claim empty 360000 (⟨637321,-51563,-413767,647165,-42969,-408756⟩) :=
  divide 0 barrier179 barrier180
private theorem barrier182 : Claim empty 360000 (⟨637321,-51563,-408756,639782,-47266,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier183 : Claim empty 360000 (⟨639782,-51563,-408756,642243,-47266,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier184 : Claim empty 360000 (⟨637321,-51563,-408756,642243,-47266,-406251⟩) :=
  divide 0 barrier182 barrier183
private theorem barrier185 : Claim empty 360000 (⟨637321,-51563,-406251,642243,-47266,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier186 : Claim empty 360000 (⟨637321,-51563,-408756,642243,-47266,-403745⟩) :=
  divide 2 barrier184 barrier185
private theorem barrier187 : Claim empty 360000 (⟨637321,-47266,-408756,639782,-42969,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier188 : Claim empty 360000 (⟨639782,-47266,-408756,642243,-42969,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier189 : Claim empty 360000 (⟨637321,-47266,-408756,642243,-42969,-406251⟩) :=
  divide 0 barrier187 barrier188
private theorem barrier190 : Claim empty 360000 (⟨637321,-47266,-406251,642243,-42969,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier191 : Claim empty 360000 (⟨637321,-47266,-408756,642243,-42969,-403745⟩) :=
  divide 2 barrier189 barrier190
private theorem barrier192 : Claim empty 360000 (⟨637321,-51563,-408756,642243,-42969,-403745⟩) :=
  divide 1 barrier186 barrier191
private theorem barrier193 : Claim empty 360000 (⟨642243,-51563,-408756,647165,-42969,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier194 : Claim empty 360000 (⟨637321,-51563,-408756,647165,-42969,-403745⟩) :=
  divide 0 barrier192 barrier193
private theorem barrier195 : Claim empty 360000 (⟨637321,-51563,-413767,647165,-42969,-403745⟩) :=
  divide 2 barrier181 barrier194
private theorem barrier196 : Claim empty 360000 (⟨637321,-42969,-413767,642243,-38672,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier197 : Claim empty 360000 (⟨637321,-42969,-411262,642243,-38672,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier198 : Claim empty 360000 (⟨637321,-42969,-413767,642243,-38672,-408756⟩) :=
  divide 2 barrier196 barrier197
private theorem barrier199 : Claim empty 360000 (⟨637321,-38672,-413767,642243,-34375,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier200 : Claim empty 360000 (⟨637321,-38672,-411262,642243,-34375,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier201 : Claim empty 360000 (⟨637321,-38672,-413767,642243,-34375,-408756⟩) :=
  divide 2 barrier199 barrier200
private theorem barrier202 : Claim empty 360000 (⟨637321,-42969,-413767,642243,-34375,-408756⟩) :=
  divide 1 barrier198 barrier201
private theorem barrier203 : Claim empty 360000 (⟨642243,-42969,-413767,647165,-34375,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier204 : Claim empty 360000 (⟨637321,-42969,-413767,647165,-34375,-408756⟩) :=
  divide 0 barrier202 barrier203
private theorem barrier205 : Claim empty 360000 (⟨637321,-42969,-408756,639782,-38672,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier206 : Claim empty 360000 (⟨639782,-42969,-408756,642243,-38672,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier207 : Claim empty 360000 (⟨637321,-42969,-408756,642243,-38672,-406251⟩) :=
  divide 0 barrier205 barrier206
private theorem barrier208 : Claim empty 360000 (⟨637321,-42969,-406251,642243,-38672,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier209 : Claim empty 360000 (⟨637321,-42969,-408756,642243,-38672,-403745⟩) :=
  divide 2 barrier207 barrier208
private theorem barrier210 : Claim empty 360000 (⟨637321,-38672,-408756,639782,-34375,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier211 : Claim empty 360000 (⟨639782,-38672,-408756,642243,-34375,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier212 : Claim empty 360000 (⟨637321,-38672,-408756,642243,-34375,-406251⟩) :=
  divide 0 barrier210 barrier211
private theorem barrier213 : Claim empty 360000 (⟨637321,-38672,-406251,642243,-34375,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier214 : Claim empty 360000 (⟨637321,-38672,-408756,642243,-34375,-403745⟩) :=
  divide 2 barrier212 barrier213
private theorem barrier215 : Claim empty 360000 (⟨637321,-42969,-408756,642243,-34375,-403745⟩) :=
  divide 1 barrier209 barrier214
private theorem barrier216 : Claim empty 360000 (⟨642243,-42969,-408756,647165,-34375,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier217 : Claim empty 360000 (⟨637321,-42969,-408756,647165,-34375,-403745⟩) :=
  divide 0 barrier215 barrier216
private theorem barrier218 : Claim empty 360000 (⟨637321,-42969,-413767,647165,-34375,-403745⟩) :=
  divide 2 barrier204 barrier217
private theorem barrier219 : Claim empty 360000 (⟨637321,-51563,-413767,647165,-34375,-403745⟩) :=
  divide 1 barrier195 barrier218
private theorem barrier220 : Claim empty 360000 (⟨647165,-51563,-413767,657010,-34375,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier221 : Claim empty 360000 (⟨637321,-51563,-413767,657010,-34375,-403745⟩) :=
  divide 0 barrier219 barrier220
private theorem barrier222 : Claim empty 360000 (⟨637321,-51563,-423789,657010,-34375,-403745⟩) :=
  divide 2 barrier172 barrier221
private theorem barrier223 : Claim empty 360000 (⟨637321,-68750,-423789,657010,-34375,-403745⟩) :=
  divide 1 barrier145 barrier222
private theorem barrier224 : Claim empty 360000 (⟨617633,-68750,-423789,657010,-34375,-403745⟩) :=
  divide 0 barrier98 barrier223
private theorem barrier225 : Claim empty 360000 (⟨617633,-68750,-403745,627477,-51563,-393723⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier226 : Claim empty 360000 (⟨627477,-68750,-403745,637321,-60157,-393723⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.hit (-94) (184)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier227 : Claim empty 360000 (⟨627477,-60157,-403745,637321,-51563,-393723⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier228 : Claim empty 360000 (⟨627477,-68750,-403745,637321,-51563,-393723⟩) :=
  divide 1 barrier226 barrier227
private theorem barrier229 : Claim empty 360000 (⟨617633,-68750,-403745,637321,-51563,-393723⟩) :=
  divide 0 barrier225 barrier228
private theorem barrier230 : Claim empty 360000 (⟨617633,-68750,-393723,637321,-51563,-383701⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier231 : Claim empty 360000 (⟨617633,-68750,-403745,637321,-51563,-383701⟩) :=
  divide 2 barrier229 barrier230
private theorem barrier232 : Claim empty 360000 (⟨617633,-51563,-403745,627477,-34375,-393723⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier233 : Claim empty 360000 (⟨627477,-51563,-403745,637321,-42969,-393723⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier234 : Claim empty 360000 (⟨627477,-42969,-403745,637321,-34375,-393723⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier235 : Claim empty 360000 (⟨627477,-51563,-403745,637321,-34375,-393723⟩) :=
  divide 1 barrier233 barrier234
private theorem barrier236 : Claim empty 360000 (⟨617633,-51563,-403745,637321,-34375,-393723⟩) :=
  divide 0 barrier232 barrier235
private theorem barrier237 : Claim empty 360000 (⟨617633,-51563,-393723,627477,-34375,-383701⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier238 : Claim empty 360000 (⟨627477,-51563,-393723,637321,-42969,-383701⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier239 : Claim empty 360000 (⟨627477,-42969,-393723,637321,-34375,-388712⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier240 : Claim empty 360000 (⟨627477,-42969,-388712,637321,-34375,-383701⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier241 : Claim empty 360000 (⟨627477,-42969,-393723,637321,-34375,-383701⟩) :=
  divide 2 barrier239 barrier240
private theorem barrier242 : Claim empty 360000 (⟨627477,-51563,-393723,637321,-34375,-383701⟩) :=
  divide 1 barrier238 barrier241
private theorem barrier243 : Claim empty 360000 (⟨617633,-51563,-393723,637321,-34375,-383701⟩) :=
  divide 0 barrier237 barrier242
private theorem barrier244 : Claim empty 360000 (⟨617633,-51563,-403745,637321,-34375,-383701⟩) :=
  divide 2 barrier236 barrier243
private theorem barrier245 : Claim empty 360000 (⟨617633,-68750,-403745,637321,-34375,-383701⟩) :=
  divide 1 barrier231 barrier244
private theorem barrier246 : Claim empty 360000 (⟨637321,-68750,-403745,657010,-34375,-383701⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier247 : Claim empty 360000 (⟨617633,-68750,-403745,657010,-34375,-383701⟩) :=
  divide 0 barrier245 barrier246
private theorem barrier248 : Claim empty 360000 (⟨617633,-68750,-423789,657010,-34375,-383701⟩) :=
  divide 2 barrier224 barrier247
private theorem barrier249 : Claim empty 360000 (⟨617633,-34375,-423789,637321,0,-403745⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier250 : Claim empty 360000 (⟨637321,-34375,-423789,642243,-25782,-418778⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier251 : Claim empty 360000 (⟨642243,-34375,-423789,647165,-30079,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier252 : Claim empty 360000 (⟨642243,-34375,-421284,647165,-30079,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier253 : Claim empty 360000 (⟨642243,-34375,-423789,647165,-30079,-418778⟩) :=
  divide 2 barrier251 barrier252
private theorem barrier254 : Claim empty 360000 (⟨642243,-30079,-423789,647165,-25782,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier255 : Claim empty 360000 (⟨642243,-30079,-421284,647165,-25782,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier256 : Claim empty 360000 (⟨642243,-30079,-423789,647165,-25782,-418778⟩) :=
  divide 2 barrier254 barrier255
private theorem barrier257 : Claim empty 360000 (⟨642243,-34375,-423789,647165,-25782,-418778⟩) :=
  divide 1 barrier253 barrier256
private theorem barrier258 : Claim empty 360000 (⟨637321,-34375,-423789,647165,-25782,-418778⟩) :=
  divide 0 barrier250 barrier257
private theorem barrier259 : Claim empty 360000 (⟨637321,-34375,-418778,642243,-30079,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier260 : Claim empty 360000 (⟨637321,-30079,-418778,642243,-25782,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier261 : Claim empty 360000 (⟨637321,-34375,-418778,642243,-25782,-413767⟩) :=
  divide 1 barrier259 barrier260
private theorem barrier262 : Claim empty 360000 (⟨642243,-34375,-418778,647165,-25782,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier263 : Claim empty 360000 (⟨637321,-34375,-418778,647165,-25782,-413767⟩) :=
  divide 0 barrier261 barrier262
private theorem barrier264 : Claim empty 360000 (⟨637321,-34375,-423789,647165,-25782,-413767⟩) :=
  divide 2 barrier258 barrier263
private theorem barrier265 : Claim empty 360000 (⟨637321,-25782,-423789,642243,-17188,-418778⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier266 : Claim empty 360000 (⟨642243,-25782,-423789,647165,-21485,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier267 : Claim empty 360000 (⟨642243,-25782,-421284,647165,-21485,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier268 : Claim empty 360000 (⟨642243,-25782,-423789,647165,-21485,-418778⟩) :=
  divide 2 barrier266 barrier267
private theorem barrier269 : Claim empty 360000 (⟨642243,-21485,-423789,647165,-17188,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier270 : Claim empty 360000 (⟨642243,-21485,-421284,647165,-17188,-418778⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier271 : Claim empty 360000 (⟨642243,-21485,-423789,647165,-17188,-418778⟩) :=
  divide 2 barrier269 barrier270
private theorem barrier272 : Claim empty 360000 (⟨642243,-25782,-423789,647165,-17188,-418778⟩) :=
  divide 1 barrier268 barrier271
private theorem barrier273 : Claim empty 360000 (⟨637321,-25782,-423789,647165,-17188,-418778⟩) :=
  divide 0 barrier265 barrier272
private theorem barrier274 : Claim empty 360000 (⟨637321,-25782,-418778,642243,-21485,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier275 : Claim empty 360000 (⟨637321,-21485,-418778,642243,-17188,-416273⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier276 : Claim empty 360000 (⟨637321,-21485,-416273,639782,-17188,-413767⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier277 : Claim empty 360000 (⟨639782,-21485,-416273,642243,-19337,-413767⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier278 : Claim empty 360000 (⟨639782,-19337,-416273,642243,-17188,-413767⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier279 : Claim empty 360000 (⟨639782,-21485,-416273,642243,-17188,-413767⟩) :=
  divide 1 barrier277 barrier278
private theorem barrier280 : Claim empty 360000 (⟨637321,-21485,-416273,642243,-17188,-413767⟩) :=
  divide 0 barrier276 barrier279
private theorem barrier281 : Claim empty 360000 (⟨637321,-21485,-418778,642243,-17188,-413767⟩) :=
  divide 2 barrier275 barrier280
private theorem barrier282 : Claim empty 360000 (⟨637321,-25782,-418778,642243,-17188,-413767⟩) :=
  divide 1 barrier274 barrier281
private theorem barrier283 : Claim empty 360000 (⟨642243,-25782,-418778,647165,-17188,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier284 : Claim empty 360000 (⟨637321,-25782,-418778,647165,-17188,-413767⟩) :=
  divide 0 barrier282 barrier283
private theorem barrier285 : Claim empty 360000 (⟨637321,-25782,-423789,647165,-17188,-413767⟩) :=
  divide 2 barrier273 barrier284
private theorem barrier286 : Claim empty 360000 (⟨637321,-34375,-423789,647165,-17188,-413767⟩) :=
  divide 1 barrier264 barrier285
private theorem barrier287 : Claim empty 360000 (⟨647165,-34375,-423789,657010,-17188,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier288 : Claim empty 360000 (⟨637321,-34375,-423789,657010,-17188,-413767⟩) :=
  divide 0 barrier286 barrier287
private theorem barrier289 : Claim empty 360000 (⟨637321,-34375,-413767,642243,-30079,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier290 : Claim empty 360000 (⟨637321,-34375,-411262,642243,-30079,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier291 : Claim empty 360000 (⟨637321,-34375,-413767,642243,-30079,-408756⟩) :=
  divide 2 barrier289 barrier290
private theorem barrier292 : Claim empty 360000 (⟨637321,-30079,-413767,642243,-25782,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier293 : Claim empty 360000 (⟨637321,-30079,-411262,642243,-25782,-408756⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier294 : Claim empty 360000 (⟨637321,-30079,-413767,642243,-25782,-408756⟩) :=
  divide 2 barrier292 barrier293
private theorem barrier295 : Claim empty 360000 (⟨637321,-34375,-413767,642243,-25782,-408756⟩) :=
  divide 1 barrier291 barrier294
private theorem barrier296 : Claim empty 360000 (⟨642243,-34375,-413767,647165,-25782,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier297 : Claim empty 360000 (⟨637321,-34375,-413767,647165,-25782,-408756⟩) :=
  divide 0 barrier295 barrier296
private theorem barrier298 : Claim empty 360000 (⟨637321,-34375,-408756,639782,-30079,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier299 : Claim empty 360000 (⟨639782,-34375,-408756,642243,-30079,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier300 : Claim empty 360000 (⟨637321,-34375,-408756,642243,-30079,-406251⟩) :=
  divide 0 barrier298 barrier299
private theorem barrier301 : Claim empty 360000 (⟨637321,-34375,-406251,642243,-30079,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier302 : Claim empty 360000 (⟨637321,-34375,-408756,642243,-30079,-403745⟩) :=
  divide 2 barrier300 barrier301
private theorem barrier303 : Claim empty 360000 (⟨637321,-30079,-408756,639782,-25782,-406251⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier304 : Claim empty 360000 (⟨639782,-30079,-408756,642243,-25782,-406251⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier305 : Claim empty 360000 (⟨637321,-30079,-408756,642243,-25782,-406251⟩) :=
  divide 0 barrier303 barrier304
private theorem barrier306 : Claim empty 360000 (⟨637321,-30079,-406251,642243,-25782,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier307 : Claim empty 360000 (⟨637321,-30079,-408756,642243,-25782,-403745⟩) :=
  divide 2 barrier305 barrier306
private theorem barrier308 : Claim empty 360000 (⟨637321,-34375,-408756,642243,-25782,-403745⟩) :=
  divide 1 barrier302 barrier307
private theorem barrier309 : Claim empty 360000 (⟨642243,-34375,-408756,647165,-25782,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier310 : Claim empty 360000 (⟨637321,-34375,-408756,647165,-25782,-403745⟩) :=
  divide 0 barrier308 barrier309
private theorem barrier311 : Claim empty 360000 (⟨637321,-34375,-413767,647165,-25782,-403745⟩) :=
  divide 2 barrier297 barrier310
private theorem barrier312 : Claim empty 360000 (⟨637321,-25782,-413767,642243,-21485,-411262⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier313 : Claim empty 360000 (⟨637321,-25782,-411262,639782,-23634,-408756⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier314 : Claim empty 360000 (⟨637321,-23634,-411262,639782,-21485,-408756⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier315 : Claim empty 360000 (⟨637321,-25782,-411262,639782,-21485,-408756⟩) :=
  divide 1 barrier313 barrier314
private theorem barrier316 : Claim empty 360000 (⟨639782,-25782,-411262,642243,-21485,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier317 : Claim empty 360000 (⟨637321,-25782,-411262,642243,-21485,-408756⟩) :=
  divide 0 barrier315 barrier316
private theorem barrier318 : Claim empty 360000 (⟨637321,-25782,-413767,642243,-21485,-408756⟩) :=
  divide 2 barrier312 barrier317
private theorem barrier319 : Claim empty 360000 (⟨637321,-21485,-413767,642243,-17188,-408756⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier320 : Claim empty 360000 (⟨637321,-25782,-413767,642243,-17188,-408756⟩) :=
  divide 1 barrier318 barrier319
private theorem barrier321 : Claim empty 360000 (⟨642243,-25782,-413767,647165,-17188,-408756⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier322 : Claim empty 360000 (⟨637321,-25782,-413767,647165,-17188,-408756⟩) :=
  divide 0 barrier320 barrier321
private theorem barrier323 : Claim empty 360000 (⟨637321,-25782,-408756,647165,-17188,-403745⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier324 : Claim empty 360000 (⟨637321,-25782,-413767,647165,-17188,-403745⟩) :=
  divide 2 barrier322 barrier323
private theorem barrier325 : Claim empty 360000 (⟨637321,-34375,-413767,647165,-17188,-403745⟩) :=
  divide 1 barrier311 barrier324
private theorem barrier326 : Claim empty 360000 (⟨647165,-34375,-413767,657010,-17188,-403745⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier327 : Claim empty 360000 (⟨637321,-34375,-413767,657010,-17188,-403745⟩) :=
  divide 0 barrier325 barrier326
private theorem barrier328 : Claim empty 360000 (⟨637321,-34375,-423789,657010,-17188,-403745⟩) :=
  divide 2 barrier288 barrier327
private theorem barrier329 : Claim empty 360000 (⟨637321,-17188,-423789,642243,-8594,-418778⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier330 : Claim empty 360000 (⟨642243,-17188,-423789,647165,-12891,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier331 : Claim empty 360000 (⟨642243,-17188,-421284,644704,-15040,-418778⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier332 : Claim empty 360000 (⟨642243,-15040,-421284,644704,-12891,-418778⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier333 : Claim empty 360000 (⟨642243,-17188,-421284,644704,-12891,-418778⟩) :=
  divide 1 barrier331 barrier332
private theorem barrier334 : Claim empty 360000 (⟨644704,-17188,-421284,647165,-12891,-418778⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier335 : Claim empty 360000 (⟨642243,-17188,-421284,647165,-12891,-418778⟩) :=
  divide 0 barrier333 barrier334
private theorem barrier336 : Claim empty 360000 (⟨642243,-17188,-423789,647165,-12891,-418778⟩) :=
  divide 2 barrier330 barrier335
private theorem barrier337 : Claim empty 360000 (⟨642243,-12891,-423789,647165,-8594,-421284⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier338 : Claim empty 360000 (⟨642243,-12891,-421284,647165,-8594,-418778⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier339 : Claim empty 360000 (⟨642243,-12891,-423789,647165,-8594,-418778⟩) :=
  divide 2 barrier337 barrier338
private theorem barrier340 : Claim empty 360000 (⟨642243,-17188,-423789,647165,-8594,-418778⟩) :=
  divide 1 barrier336 barrier339
private theorem barrier341 : Claim empty 360000 (⟨637321,-17188,-423789,647165,-8594,-418778⟩) :=
  divide 0 barrier329 barrier340
private theorem barrier342 : Claim empty 360000 (⟨637321,-17188,-418778,642243,-12891,-416273⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier343 : Claim empty 360000 (⟨637321,-17188,-416273,642243,-12891,-413767⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier344 : Claim empty 360000 (⟨637321,-17188,-418778,642243,-12891,-413767⟩) :=
  divide 2 barrier342 barrier343
private theorem barrier345 : Claim empty 360000 (⟨637321,-12891,-418778,642243,-8594,-413767⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier346 : Claim empty 360000 (⟨637321,-17188,-418778,642243,-8594,-413767⟩) :=
  divide 1 barrier344 barrier345
private theorem barrier347 : Claim empty 360000 (⟨642243,-17188,-418778,647165,-8594,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier348 : Claim empty 360000 (⟨637321,-17188,-418778,647165,-8594,-413767⟩) :=
  divide 0 barrier346 barrier347
private theorem barrier349 : Claim empty 360000 (⟨637321,-17188,-423789,647165,-8594,-413767⟩) :=
  divide 2 barrier341 barrier348
private theorem barrier350 : Claim empty 360000 (⟨637321,-8594,-423789,647165,0,-413767⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier351 : Claim empty 360000 (⟨637321,-17188,-423789,647165,0,-413767⟩) :=
  divide 1 barrier349 barrier350
private theorem barrier352 : Claim empty 360000 (⟨647165,-17188,-423789,657010,0,-413767⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier353 : Claim empty 360000 (⟨637321,-17188,-423789,657010,0,-413767⟩) :=
  divide 0 barrier351 barrier352
private theorem barrier354 : Claim empty 360000 (⟨637321,-17188,-413767,657010,0,-403745⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier355 : Claim empty 360000 (⟨637321,-17188,-423789,657010,0,-403745⟩) :=
  divide 2 barrier353 barrier354
private theorem barrier356 : Claim empty 360000 (⟨637321,-34375,-423789,657010,0,-403745⟩) :=
  divide 1 barrier328 barrier355
private theorem barrier357 : Claim empty 360000 (⟨617633,-34375,-423789,657010,0,-403745⟩) :=
  divide 0 barrier249 barrier356
private theorem barrier358 : Claim empty 360000 (⟨617633,-34375,-403745,627477,-17188,-393723⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier359 : Claim empty 360000 (⟨627477,-34375,-403745,637321,-25782,-398734⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier360 : Claim empty 360000 (⟨627477,-34375,-398734,632399,-25782,-393723⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier361 : Claim empty 360000 (⟨632399,-34375,-398734,637321,-25782,-393723⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier362 : Claim empty 360000 (⟨627477,-34375,-398734,637321,-25782,-393723⟩) :=
  divide 0 barrier360 barrier361
private theorem barrier363 : Claim empty 360000 (⟨627477,-34375,-403745,637321,-25782,-393723⟩) :=
  divide 2 barrier359 barrier362
private theorem barrier364 : Claim empty 360000 (⟨627477,-25782,-403745,637321,-17188,-393723⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier365 : Claim empty 360000 (⟨627477,-34375,-403745,637321,-17188,-393723⟩) :=
  divide 1 barrier363 barrier364
private theorem barrier366 : Claim empty 360000 (⟨617633,-34375,-403745,637321,-17188,-393723⟩) :=
  divide 0 barrier358 barrier365
private theorem barrier367 : Claim empty 360000 (⟨617633,-34375,-393723,637321,-17188,-383701⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier368 : Claim empty 360000 (⟨617633,-34375,-403745,637321,-17188,-383701⟩) :=
  divide 2 barrier366 barrier367
private theorem barrier369 : Claim empty 360000 (⟨617633,-17188,-403745,637321,0,-383701⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier370 : Claim empty 360000 (⟨617633,-34375,-403745,637321,0,-383701⟩) :=
  divide 1 barrier368 barrier369
private theorem barrier371 : Claim empty 360000 (⟨637321,-34375,-403745,657010,0,-383701⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier372 : Claim empty 360000 (⟨617633,-34375,-403745,657010,0,-383701⟩) :=
  divide 0 barrier370 barrier371
private theorem barrier373 : Claim empty 360000 (⟨617633,-34375,-423789,657010,0,-383701⟩) :=
  divide 2 barrier357 barrier372
private theorem barrier374 : Claim empty 360000 (⟨617633,-68750,-423789,657010,0,-383701⟩) :=
  divide 1 barrier248 barrier373
private theorem barrier375 : Claim empty 360000 (⟨578257,-68750,-423789,657010,0,-383701⟩) :=
  divide 0 barrier97 barrier374
private theorem barrier376 : Claim empty 360000 (⟨578257,-68750,-383701,617633,0,-343613⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier377 : Claim empty 360000 (⟨617633,-68750,-383701,637321,-51563,-363657⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier378 : Claim empty 360000 (⟨617633,-51563,-383701,627477,-34375,-373679⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier379 : Claim empty 360000 (⟨627477,-51563,-383701,637321,-42969,-373679⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier380 : Claim empty 360000 (⟨627477,-42969,-383701,637321,-34375,-373679⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier381 : Claim empty 360000 (⟨627477,-51563,-383701,637321,-34375,-373679⟩) :=
  divide 1 barrier379 barrier380
private theorem barrier382 : Claim empty 360000 (⟨617633,-51563,-383701,637321,-34375,-373679⟩) :=
  divide 0 barrier378 barrier381
private theorem barrier383 : Claim empty 360000 (⟨617633,-51563,-373679,637321,-34375,-363657⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier384 : Claim empty 360000 (⟨617633,-51563,-383701,637321,-34375,-363657⟩) :=
  divide 2 barrier382 barrier383
private theorem barrier385 : Claim empty 360000 (⟨617633,-68750,-383701,637321,-34375,-363657⟩) :=
  divide 1 barrier377 barrier384
private theorem barrier386 : Claim empty 360000 (⟨637321,-68750,-383701,657010,-34375,-363657⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier387 : Claim empty 360000 (⟨617633,-68750,-383701,657010,-34375,-363657⟩) :=
  divide 0 barrier385 barrier386
private theorem barrier388 : Claim empty 360000 (⟨617633,-68750,-363657,657010,-34375,-343613⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier389 : Claim empty 360000 (⟨617633,-68750,-383701,657010,-34375,-343613⟩) :=
  divide 2 barrier387 barrier388
private theorem barrier390 : Claim empty 360000 (⟨617633,-34375,-383701,657010,0,-343613⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier391 : Claim empty 360000 (⟨617633,-68750,-383701,657010,0,-343613⟩) :=
  divide 1 barrier389 barrier390
private theorem barrier392 : Claim empty 360000 (⟨578257,-68750,-383701,657010,0,-343613⟩) :=
  divide 0 barrier376 barrier391
private theorem barrier393 : Claim empty 360000 (⟨578257,-68750,-423789,657010,0,-343613⟩) :=
  divide 2 barrier375 barrier392
private theorem barrier394 : Claim empty 360000 (⟨578257,-137500,-423789,657010,0,-343613⟩) :=
  divide 1 barrier96 barrier393
private theorem barrier395 : Claim empty 360000 (⟨499505,-137500,-423789,657010,0,-343613⟩) :=
  divide 0 barrier71 barrier394
private theorem barrier396 : Claim empty 360000 (⟨499505,-137500,-503965,657010,0,-343613⟩) :=
  divide 2 barrier70 barrier395
private theorem barrier397 : Claim empty 360000 (⟨499505,-275000,-503965,657010,0,-343613⟩) :=
  divide 1 barrier13 barrier396
private theorem barrier398 : Claim empty 360000 (⟨342000,-275000,-503965,657010,0,-343613⟩) :=
  divide 0 barrier12 barrier397
private theorem barrier399 : Claim empty 360000 (⟨342000,-275000,-343613,499505,0,-183260⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier400 : Claim empty 360000 (⟨499505,-275000,-343613,657010,-137500,-263437⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-550) (557))) (Film.hit (-538) (557)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-513) (557)) (Film.hit (-463) (557))) (Film.hit (-411) (557))) (Film.hit (-308) (557)))) (Film.cut (Film.hit (-94) (557)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (-360) (378)))) (Film.cut (Film.hit (-308) (378)) (Film.hit (-202) (378))))) (Film.cut (Film.hit (-94) (378)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (-308) (497)))) (Film.cut (Film.hit (-94) (497)) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (-94) (401)) (Film.hit (0) (0))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier401 : Claim empty 360000 (⟨499505,-275000,-263437,657010,-137500,-183260⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (-538) (557)))))) (Film.cut (Film.cut (Film.cut (Film.hit (-513) (557)) (Film.hit (0) (0))) (Film.hit (-411) (557))) (Film.hit (-308) (557)))) (Film.cut (Film.hit (-94) (557)) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier402 : Claim empty 360000 (⟨499505,-275000,-343613,657010,-137500,-183260⟩) :=
  divide 2 barrier400 barrier401
private theorem barrier403 : Claim empty 360000 (⟨499505,-137500,-343613,578257,0,-263437⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier404 : Claim empty 360000 (⟨578257,-137500,-343613,657010,-68750,-263437⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier405 : Claim empty 360000 (⟨578257,-68750,-343613,657010,0,-263437⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier406 : Claim empty 360000 (⟨578257,-137500,-343613,657010,0,-263437⟩) :=
  divide 1 barrier404 barrier405
private theorem barrier407 : Claim empty 360000 (⟨499505,-137500,-343613,657010,0,-263437⟩) :=
  divide 0 barrier403 barrier406
private theorem barrier408 : Claim empty 360000 (⟨499505,-137500,-263437,657010,0,-183260⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier409 : Claim empty 360000 (⟨499505,-137500,-343613,657010,0,-183260⟩) :=
  divide 2 barrier407 barrier408
private theorem barrier410 : Claim empty 360000 (⟨499505,-275000,-343613,657010,0,-183260⟩) :=
  divide 1 barrier402 barrier409
private theorem barrier411 : Claim empty 360000 (⟨342000,-275000,-343613,657010,0,-183260⟩) :=
  divide 0 barrier399 barrier410
private theorem barrier412 : Claim empty 360000 (⟨342000,-275000,-503965,657010,0,-183260⟩) :=
  divide 2 barrier398 barrier411
private theorem barrier413 : Claim empty 360000 (⟨342000,-550000,-503965,657010,0,-183260⟩) :=
  divide 1 barrier11 barrier412
private theorem barrier414 : Claim empty 360000 (⟨342000,-550000,-824669,657010,0,-183260⟩) :=
  divide 2 barrier10 barrier413
private theorem barrier415 : Claim empty 360000 (⟨342000,0,-824669,657010,275000,-503965⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier416 : Claim empty 360000 (⟨342000,275000,-824669,499505,550000,-664317⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier417 : Claim empty 360000 (⟨499505,275000,-824669,657010,550000,-664317⟩) :=
  Sweep.sound (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 2 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 1 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier418 : Claim empty 360000 (⟨342000,275000,-824669,657010,550000,-664317⟩) :=
  divide 0 barrier416 barrier417
private theorem barrier419 : Claim empty 360000 (⟨342000,275000,-664317,657010,550000,-503965⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier420 : Claim empty 360000 (⟨342000,275000,-824669,657010,550000,-503965⟩) :=
  divide 2 barrier418 barrier419
private theorem barrier421 : Claim empty 360000 (⟨342000,0,-824669,657010,550000,-503965⟩) :=
  divide 1 barrier415 barrier420
private theorem barrier422 : Claim empty 360000 (⟨342000,0,-503965,499505,275000,-343613⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier423 : Claim empty 360000 (⟨499505,0,-503965,578257,137500,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier424 : Claim empty 360000 (⟨578257,0,-503965,657010,68750,-463877⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier425 : Claim empty 360000 (⟨578257,0,-463877,617633,68750,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier426 : Claim empty 360000 (⟨617633,0,-463877,637321,34375,-443833⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier427 : Claim empty 360000 (⟨637321,0,-463877,657010,17187,-443833⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier428 : Claim empty 360000 (⟨637321,17187,-463877,657010,34375,-453855⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier429 : Claim empty 360000 (⟨637321,17187,-453855,647165,34375,-443833⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier430 : Claim empty 360000 (⟨647165,17187,-453855,657010,25781,-443833⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier431 : Claim empty 360000 (⟨647165,25781,-453855,657010,34375,-443833⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier432 : Claim empty 360000 (⟨647165,17187,-453855,657010,34375,-443833⟩) :=
  divide 1 barrier430 barrier431
private theorem barrier433 : Claim empty 360000 (⟨637321,17187,-453855,657010,34375,-443833⟩) :=
  divide 0 barrier429 barrier432
private theorem barrier434 : Claim empty 360000 (⟨637321,17187,-463877,657010,34375,-443833⟩) :=
  divide 2 barrier428 barrier433
private theorem barrier435 : Claim empty 360000 (⟨637321,0,-463877,657010,34375,-443833⟩) :=
  divide 1 barrier427 barrier434
private theorem barrier436 : Claim empty 360000 (⟨617633,0,-463877,657010,34375,-443833⟩) :=
  divide 0 barrier426 barrier435
private theorem barrier437 : Claim empty 360000 (⟨617633,0,-443833,637321,34375,-423789⟩) :=
  Sweep.sound (Sweep.check 0 (Film.hit (0) (0))) (by decide +kernel)
private theorem barrier438 : Claim empty 360000 (⟨637321,0,-443833,647165,17187,-433811⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (by decide +kernel)
private theorem barrier439 : Claim empty 360000 (⟨647165,0,-443833,657010,8593,-438822⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier440 : Claim empty 360000 (⟨647165,0,-438822,652087,4296,-436317⟩) :=
  Sweep.sound (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier441 : Claim empty 360000 (⟨647165,0,-436317,652087,4296,-433811⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier442 : Claim empty 360000 (⟨647165,0,-438822,652087,4296,-433811⟩) :=
  divide 2 barrier440 barrier441
private theorem barrier443 : Claim empty 360000 (⟨647165,4296,-438822,652087,8593,-433811⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier444 : Claim empty 360000 (⟨647165,0,-438822,652087,8593,-433811⟩) :=
  divide 1 barrier442 barrier443
private theorem barrier445 : Claim empty 360000 (⟨652087,0,-438822,657010,8593,-433811⟩) :=
  Sweep.sound (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier446 : Claim empty 360000 (⟨647165,0,-438822,657010,8593,-433811⟩) :=
  divide 0 barrier444 barrier445
private theorem barrier447 : Claim empty 360000 (⟨647165,0,-443833,657010,8593,-433811⟩) :=
  divide 2 barrier439 barrier446
private theorem barrier448 : Claim empty 360000 (⟨647165,8593,-443833,657010,17187,-433811⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier449 : Claim empty 360000 (⟨647165,0,-443833,657010,17187,-433811⟩) :=
  divide 1 barrier447 barrier448
private theorem barrier450 : Claim empty 360000 (⟨637321,0,-443833,657010,17187,-433811⟩) :=
  divide 0 barrier438 barrier449
private theorem barrier451 : Claim empty 360000 (⟨637321,0,-433811,657010,17187,-423789⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier452 : Claim empty 360000 (⟨637321,0,-443833,657010,17187,-423789⟩) :=
  divide 2 barrier450 barrier451
private theorem barrier453 : Claim empty 360000 (⟨637321,17187,-443833,657010,34375,-423789⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier454 : Claim empty 360000 (⟨637321,0,-443833,657010,34375,-423789⟩) :=
  divide 1 barrier452 barrier453
private theorem barrier455 : Claim empty 360000 (⟨617633,0,-443833,657010,34375,-423789⟩) :=
  divide 0 barrier437 barrier454
private theorem barrier456 : Claim empty 360000 (⟨617633,0,-463877,657010,34375,-423789⟩) :=
  divide 2 barrier436 barrier455
private theorem barrier457 : Claim empty 360000 (⟨617633,34375,-463877,657010,68750,-423789⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))) (by decide +kernel)
private theorem barrier458 : Claim empty 360000 (⟨617633,0,-463877,657010,68750,-423789⟩) :=
  divide 1 barrier456 barrier457
private theorem barrier459 : Claim empty 360000 (⟨578257,0,-463877,657010,68750,-423789⟩) :=
  divide 0 barrier425 barrier458
private theorem barrier460 : Claim empty 360000 (⟨578257,0,-503965,657010,68750,-423789⟩) :=
  divide 2 barrier424 barrier459
private theorem barrier461 : Claim empty 360000 (⟨578257,68750,-503965,657010,137500,-423789⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.check 0 (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier462 : Claim empty 360000 (⟨578257,0,-503965,657010,137500,-423789⟩) :=
  divide 1 barrier460 barrier461
private theorem barrier463 : Claim empty 360000 (⟨499505,0,-503965,657010,137500,-423789⟩) :=
  divide 0 barrier423 barrier462
private theorem barrier464 : Claim empty 360000 (⟨499505,0,-423789,657010,137500,-343613⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier465 : Claim empty 360000 (⟨499505,0,-503965,657010,137500,-343613⟩) :=
  divide 2 barrier463 barrier464
private theorem barrier466 : Claim empty 360000 (⟨499505,137500,-503965,657010,275000,-343613⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier467 : Claim empty 360000 (⟨499505,0,-503965,657010,275000,-343613⟩) :=
  divide 1 barrier465 barrier466
private theorem barrier468 : Claim empty 360000 (⟨342000,0,-503965,657010,275000,-343613⟩) :=
  divide 0 barrier422 barrier467
private theorem barrier469 : Claim empty 360000 (⟨342000,0,-343613,657010,275000,-183260⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))) (by decide +kernel)
private theorem barrier470 : Claim empty 360000 (⟨342000,0,-503965,657010,275000,-183260⟩) :=
  divide 2 barrier468 barrier469
private theorem barrier471 : Claim empty 360000 (⟨342000,275000,-503965,657010,550000,-183260⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (1061) (2002)) (Film.hit (1061) (1911))) (Film.hit (1061) (1739))) (Film.hit (1061) (1430))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (1265) (1739)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (1061) (2002)) (Film.hit (1061) (1911))) (Film.hit (1061) (1739))) (Film.hit (1061) (1430))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (922) (1911)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (922) (2002)) (Film.cut (Film.hit (922) (1956)) (Film.hit (922) (1911)))) (Film.cut (Film.hit (922) (1823)) (Film.hit (922) (1739)))) (Film.cut (Film.hit (922) (1580)) (Film.hit (0) (0)))) (Film.cut (Film.hit (922) (1153)) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (1265) (1739)) (Film.hit (1265) (1430))) (Film.hit (1265) (903)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier472 : Claim empty 360000 (⟨342000,0,-503965,657010,550000,-183260⟩) :=
  divide 1 barrier470 barrier471
private theorem barrier473 : Claim empty 360000 (⟨342000,0,-824669,657010,550000,-183260⟩) :=
  divide 2 barrier421 barrier472
private theorem barrier474 : Claim empty 360000 (⟨342000,-550000,-824669,657010,550000,-183260⟩) :=
  divide 1 barrier414 barrier473
private theorem barrier475 : Claim empty 360000 (⟨342000,-550000,-1466077,657010,550000,-183260⟩) :=
  divide 2 barrier9 barrier474
private theorem barrier476 : Claim empty 360000 (⟨342000,-550000,-183260,657010,-275000,137444⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (-884) (1027)) (Film.hit (-706) (1027))) (Film.hit (-513) (1027))) (Film.hit (-94) (1027))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.hit (-94) (726)))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier477 : Claim empty 360000 (⟨342000,-275000,-183260,657010,0,137444⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 3 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0))))))))))) (by decide +kernel)
private theorem barrier478 : Claim empty 360000 (⟨342000,-550000,-183260,657010,0,137444⟩) :=
  divide 1 barrier476 barrier477
private theorem barrier479 : Claim empty 360000 (⟨342000,-550000,137444,657010,-275000,458149⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 3 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))) (by decide +kernel)
private theorem barrier480 : Claim empty 360000 (⟨342000,-275000,137444,657010,0,458149⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier481 : Claim empty 360000 (⟨342000,-550000,137444,657010,0,458149⟩) :=
  divide 1 barrier479 barrier480
private theorem barrier482 : Claim empty 360000 (⟨342000,-550000,-183260,657010,0,458149⟩) :=
  divide 2 barrier478 barrier481
private theorem barrier483 : Claim empty 360000 (⟨342000,0,-183260,657010,550000,458149⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (922) (1911)) (Film.hit (922) (1739))) (Film.cut (Film.hit (922) (1580)) (Film.hit (922) (1430)))) (Film.cut (Film.hit (922) (1153)) (Film.hit (922) (903)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (726) (1739)) (Film.hit (0) (0))) (Film.hit (726) (903)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (726) (1739)) (Film.cut (Film.hit (726) (1580)) (Film.hit (726) (1430)))) (Film.cut (Film.cut (Film.hit (726) (1288)) (Film.hit (726) (1153))) (Film.hit (726) (903)))))))
 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1) (1739)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (-1) (1153)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1) (1739)) (Film.cut (Film.hit (-1) (1580)) (Film.hit (-1) (1430)))) (Film.cut (Film.cut (Film.hit (-1) (1288)) (Film.hit (-1) (1153))) (Film.cut (Film.hit (-1) (1023)) (Film.hit (-1) (903)))))))
 (Sweep.check 4 (Film.cut (Film.hit (492) (1430)) (Film.cut (Film.hit (492) (1153)) (Film.hit (492) (903))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1) (1739)) (Film.hit (-1) (1430))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.hit (726) (1430)) (Film.cut (Film.hit (726) (1153)) (Film.hit (726) (903))))))) (by decide +kernel)
private theorem barrier484 : Claim empty 360000 (⟨342000,-550000,-183260,657010,550000,458149⟩) :=
  divide 1 barrier482 barrier483
private theorem barrier485 : Claim empty 360000 (⟨342000,-550000,458149,657010,-275000,618501⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier486 : Claim empty 360000 (⟨342000,-550000,618501,657010,-275000,778853⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier487 : Claim empty 360000 (⟨342000,-550000,458149,657010,-275000,778853⟩) :=
  divide 2 barrier485 barrier486
private theorem barrier488 : Claim empty 360000 (⟨342000,-275000,458149,657010,0,618501⟩) :=
  Sweep.sound (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-580) (1739)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))) (by decide +kernel)
private theorem barrier489 : Claim empty 360000 (⟨342000,-275000,618501,499505,-137500,778853⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (-909) (1153)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-909) (1739)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier490 : Claim empty 360000 (⟨342000,-137500,618501,499505,0,778853⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-635) (1739)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-364) (1739)) (Film.hit (-364) (1430))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-364) (1153))) (Film.cut (Film.hit (-364) (1023)) (Film.hit (-364) (903)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-580) (1739)) (Film.hit (-580) (1430))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (-701) (1911)) (Film.hit (-701) (1739))) (Film.cut (Film.hit (-701) (1580)) (Film.hit (0) (0)))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (-701) (1023))) (Film.cut (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (-701) (976)) (Film.hit (-701) (961)))) (Film.cut (Film.cut (Film.hit (-701) (945)) (Film.hit (-701) (930))) (Film.cut (Film.hit (-701) (915)) (Film.hit (-701) (903)))))))))) (by decide +kernel)
private theorem barrier491 : Claim empty 360000 (⟨342000,-275000,618501,499505,0,778853⟩) :=
  divide 1 barrier489 barrier490
private theorem barrier492 : Claim empty 360000 (⟨499505,-275000,618501,657010,0,778853⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (-923) (1911)) (Film.hit (-923) (1739))) (Film.hit (-923) (1430))) (Film.cut (Film.hit (-923) (1153)) (Film.hit (0) (0))))) (by decide +kernel)
private theorem barrier493 : Claim empty 360000 (⟨342000,-275000,618501,657010,0,778853⟩) :=
  divide 0 barrier491 barrier492
private theorem barrier494 : Claim empty 360000 (⟨342000,-275000,458149,657010,0,778853⟩) :=
  divide 2 barrier488 barrier493
private theorem barrier495 : Claim empty 360000 (⟨342000,-550000,458149,657010,0,778853⟩) :=
  divide 1 barrier487 barrier494
private theorem barrier496 : Claim empty 360000 (⟨342000,-550000,778853,657010,-275000,1099558⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))))
 (Sweep.fork 0 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-1780) (2073)) (Film.hit (-1780) (2049))) (Film.cut (Film.hit (-1780) (2025)) (Film.hit (-1780) (2002)))) (Film.cut (Film.cut (Film.hit (-1780) (1979)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (-1529) (1911)) (Film.hit (-1529) (1739))) (Film.hit (-1529) (1430))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))) (by decide +kernel)
private theorem barrier497 : Claim empty 360000 (⟨342000,-275000,778853,657010,0,1099558⟩) :=
  Sweep.sound (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.fork 1 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1242) (1739)) (Film.hit (0) (0))) (Film.cut (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.fork 2 (Sweep.fork 0 (Sweep.check 0 (Film.hit (0) (0)))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-909) (1739)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-995) (1739)) (Film.hit (-995) (1430))) (Film.cut (Film.hit (-995) (1153)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0)))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1062) (1739)) (Film.hit (0) (0))) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-1242) (2002)) (Film.hit (-1242) (1911))) (Film.hit (-1242) (1739))) (Film.cut (Film.hit (-1242) (1580)) (Film.hit (0) (0)))) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.cut (Film.hit (0) (0)) (Film.hit (0) (0))))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-701) (1739)) (Film.hit (-701) (1430))) (Film.cut (Film.cut (Film.hit (-701) (1288)) (Film.hit (-701) (1153))) (Film.cut (Film.hit (-701) (1023)) (Film.hit (-701) (903)))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.hit (-923) (1911)) (Film.hit (-923) (1739))) (Film.hit (-923) (1430))) (Film.cut (Film.hit (-923) (1153)) (Film.hit (-923) (903))))))
 (Sweep.fork 0 (Sweep.fork 1 (Sweep.check 4 (Film.cut (Film.cut (Film.cut (Film.cut (Film.hit (-1242) (2002)) (Film.hit (-1242) (1911))) (Film.hit (-1242) (1739))) (Film.cut (Film.hit (-1242) (1580)) (Film.hit (-1242) (1430)))) (Film.cut (Film.hit (-1242) (1153)) (Film.hit (-1242) (903)))))
 (Sweep.check 4 (Film.cut (Film.hit (-701) (1430)) (Film.cut (Film.hit (-701) (1153)) (Film.hit (-701) (903))))))
 (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-923) (1739)) (Film.hit (-923) (1430))) (Film.cut (Film.hit (-923) (1153)) (Film.hit (-923) (903))))))) (by decide +kernel)
private theorem barrier498 : Claim empty 360000 (⟨342000,-550000,778853,657010,0,1099558⟩) :=
  divide 1 barrier496 barrier497
private theorem barrier499 : Claim empty 360000 (⟨342000,-550000,458149,657010,0,1099558⟩) :=
  divide 2 barrier495 barrier498
private theorem barrier500 : Claim empty 360000 (⟨342000,0,458149,657010,550000,1099558⟩) :=
  Sweep.sound (Sweep.check 4 (Film.cut (Film.cut (Film.hit (-1) (1739)) (Film.hit (-1) (1430))) (Film.cut (Film.hit (-1) (1153)) (Film.hit (-1) (903))))) (by decide +kernel)
private theorem barrier501 : Claim empty 360000 (⟨342000,-550000,458149,657010,550000,1099558⟩) :=
  divide 1 barrier499 barrier500
private theorem barrier502 : Claim empty 360000 (⟨342000,-550000,-183260,657010,550000,1099558⟩) :=
  divide 2 barrier484 barrier501
theorem barrier : Claim empty 360000 (foundation 7) :=
  divide 2 barrier475 barrier502
end
end ElevenPilot.Clearing.Ring
