module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE003.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEioc : CheckedE 3702286483662911 3757433308264546 := .leaf (by decide +kernel)
theorem zEjoc : CheckedE 3757433308264546 3812472424224379 := .leaf (by decide +kernel)
theorem zEkoc : CheckedE 3702286483662911 3812472424224379 := .cut 3757433308264546 zEioc zEjoc
theorem zEloc : CheckedE 3812472424224379 3867511540184212 := .leaf (by decide +kernel)
theorem zEmoc : CheckedE 3867511540184212 3922819401827442 := .leaf (by decide +kernel)
theorem zEnoc : CheckedE 3812472424224379 3922819401827442 := .cut 3867511540184212 zEloc zEmoc
theorem zEooc : CheckedE 3702286483662911 3922819401827442 := .cut 3812472424224379 zEkoc zEnoc
theorem zEpoc : CheckedE 3922819401827442 3977938222927946 := .leaf (by decide +kernel)
theorem zEqoc : CheckedE 3977938222927946 4030877051592345 := .leaf (by decide +kernel)
theorem zEroc : CheckedE 3922819401827442 4030877051592345 := .cut 3977938222927946 zEpoc zEqoc
theorem zEsoc : CheckedE 4030877051592345 4080817391914423 := .leaf (by decide +kernel)
theorem zEtoc : CheckedE 4080817391914423 4128441163715700 := .leaf (by decide +kernel)
theorem zEuoc : CheckedE 4128441163715700 4173507018086242 := .leaf (by decide +kernel)
theorem zEvoc : CheckedE 4080817391914423 4173507018086242 := .cut 4128441163715700 zEtoc zEuoc
theorem zEwoc : CheckedE 4030877051592345 4173507018086242 := .cut 4080817391914423 zEsoc zEvoc
theorem zExoc : CheckedE 3922819401827442 4173507018086242 := .cut 4030877051592345 zEroc zEwoc
theorem zEyoc : CheckedE 3702286483662911 4173507018086242 := .cut 3922819401827442 zEooc zExoc
theorem zEzoc : CheckedE 4173507018086242 4216130338357598 := .leaf (by decide +kernel)
theorem zEAoc : CheckedE 4216130338357598 4256422695801614 := .leaf (by decide +kernel)
theorem zEBoc : CheckedE 4173507018086242 4256422695801614 := .cut 4216130338357598 zEzoc zEAoc
theorem zECoc : CheckedE 4256422695801614 4294491890945251 := .leaf (by decide +kernel)
theorem zEDoc : CheckedE 4294491890945251 4330460588505276 := .leaf (by decide +kernel)
theorem zEEoc : CheckedE 4256422695801614 4330460588505276 := .cut 4294491890945251 zECoc zEDoc
theorem zEFoc : CheckedE 4173507018086242 4330460588505276 := .cut 4256422695801614 zEBoc zEEoc
theorem zEGoc : CheckedE 4330460588505276 4364462247917485 := .leaf (by decide +kernel)
theorem zEHoc : CheckedE 4364462247917485 4396587839207827 := .leaf (by decide +kernel)
theorem zEIoc : CheckedE 4330460588505276 4396587839207827 := .cut 4364462247917485 zEGoc zEHoc
theorem zEJoc : CheckedE 4396587839207827 4426956562224477 := .leaf (by decide +kernel)
theorem zEKoc : CheckedE 4426956562224477 4455649667223117 := .leaf (by decide +kernel)
theorem zELoc : CheckedE 4455649667223117 4482731587126617 := .leaf (by decide +kernel)
theorem zEMoc : CheckedE 4426956562224477 4482731587126617 := .cut 4455649667223117 zEKoc zELoc
theorem zENoc : CheckedE 4396587839207827 4482731587126617 := .cut 4426956562224477 zEJoc zEMoc
theorem zEOoc : CheckedE 4330460588505276 4482731587126617 := .cut 4396587839207827 zEIoc zENoc
theorem zEPoc : CheckedE 4173507018086242 4482731587126617 := .cut 4330460588505276 zEFoc zEOoc
theorem zEQoc : CheckedE 3702286483662911 4482731587126617 := .cut 4173507018086242 zEyoc zEPoc
theorem zERoc : CheckedE 4482731587126617 4508213452192068 := .leaf (by decide +kernel)
theorem zESoc : CheckedE 4508213452192068 4532662604952618 := .leaf (by decide +kernel)
theorem zEToc : CheckedE 4482731587126617 4532662604952618 := .cut 4508213452192068 zERoc zESoc
theorem zEUoc : CheckedE 4532662604952618 4555798570797316 := .leaf (by decide +kernel)
theorem zEVoc : CheckedE 4555798570797316 4577703179084848 := .leaf (by decide +kernel)
theorem zEWoc : CheckedE 4532662604952618 4577703179084848 := .cut 4555798570797316 zEUoc zEVoc
theorem zEXoc : CheckedE 4482731587126617 4577703179084848 := .cut 4532662604952618 zEToc zEWoc
theorem zEYoc : CheckedE 4577703179084848 4598441965935200 := .leaf (by decide +kernel)
theorem zEZoc : CheckedE 4598441965935200 4618066853101206 := .leaf (by decide +kernel)
theorem zEapc : CheckedE 4577703179084848 4618066853101206 := .cut 4598441965935200 zEYoc zEZoc
theorem zEbpc : CheckedE 4618066853101206 4636647251643629 := .leaf (by decide +kernel)
theorem zEcpc : CheckedE 4636647251643629 4654238752021438 := .leaf (by decide +kernel)
theorem zEdpc : CheckedE 4654238752021438 4670876806822127 := .leaf (by decide +kernel)
theorem zEepc : CheckedE 4636647251643629 4670876806822127 := .cut 4654238752021438 zEcpc zEdpc
theorem zEfpc : CheckedE 4618066853101206 4670876806822127 := .cut 4636647251643629 zEbpc zEepc
theorem zEgpc : CheckedE 4577703179084848 4670876806822127 := .cut 4618066853101206 zEapc zEfpc
theorem zEhpc : CheckedE 4482731587126617 4670876806822127 := .cut 4577703179084848 zEXoc zEgpc
theorem zEipc : CheckedE 4670876806822127 4686572471800119 := .leaf (by decide +kernel)
theorem zEjpc : CheckedE 4686572471800119 4701080232446280 := .leaf (by decide +kernel)
theorem zEkpc : CheckedE 4670876806822127 4701080232446280 := .cut 4686572471800119 zEipc zEjpc
theorem zElpc : CheckedE 4701080232446280 4715552573754924 := .leaf (by decide +kernel)
theorem zEmpc : CheckedE 4715552573754924 4729275858335677 := .leaf (by decide +kernel)
theorem zEnpc : CheckedE 4701080232446280 4729275858335677 := .cut 4715552573754924 zElpc zEmpc
theorem zEopc : CheckedE 4670876806822127 4729275858335677 := .cut 4701080232446280 zEkpc zEnpc
theorem zEppc : CheckedE 4729275858335677 4742288855726213 := .leaf (by decide +kernel)
theorem zEqpc : CheckedE 4742288855726213 4754628328837745 := .leaf (by decide +kernel)
theorem zErpc : CheckedE 4729275858335677 4754628328837745 := .cut 4742288855726213 zEppc zEqpc
theorem zEspc : CheckedE 4754628328837745 4766323112680265 := .leaf (by decide +kernel)
theorem zEtpc : CheckedE 4766323112680265 4777395469062415 := .leaf (by decide +kernel)
theorem zEupc : CheckedE 4777395469062415 4787856899530900 := .leaf (by decide +kernel)
theorem zEvpc : CheckedE 4766323112680265 4787856899530900 := .cut 4777395469062415 zEtpc zEupc
theorem zEwpc : CheckedE 4754628328837745 4787856899530900 := .cut 4766323112680265 zEspc zEvpc
theorem zExpc : CheckedE 4729275858335677 4787856899530900 := .cut 4754628328837745 zErpc zEwpc
theorem zEypc : CheckedE 4670876806822127 4787856899530900 := .cut 4729275858335677 zEopc zExpc
theorem zEzpc : CheckedE 4482731587126617 4787856899530900 := .cut 4670876806822127 zEhpc zEypc
theorem treeE3_1 : CheckedE 3702286483662911 4787856899530900 := .cut 4482731587126617 zEQoc zEzpc

end Twelve.Ang
end

