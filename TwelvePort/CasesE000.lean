module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE000.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEaaa : CheckedE 8198799550894344 8199952955259845 := .leaf (by decide +kernel)
theorem zEbaa : CheckedE 8199952955259845 8351913980414601 := .leaf (by decide +kernel)
theorem zEcaa : CheckedE 8198799550894344 8351913980414601 := .cut 8199952955259845 zEaaa zEbaa
theorem zEdaa : CheckedE 8351913980414601 8523760530345466 := .leaf (by decide +kernel)
theorem zEeaa : CheckedE 8523760530345466 8697117450344081 := .leaf (by decide +kernel)
theorem zEfaa : CheckedE 8351913980414601 8697117450344081 := .cut 8523760530345466 zEdaa zEeaa
theorem zEgaa : CheckedE 8198799550894344 8697117450344081 := .cut 8351913980414601 zEcaa zEfaa
theorem zEhaa : CheckedE 8697117450344081 8871151545811440 := .leaf (by decide +kernel)
theorem zEiaa : CheckedE 8871151545811440 9045015686107443 := .leaf (by decide +kernel)
theorem zEjaa : CheckedE 8697117450344081 9045015686107443 := .cut 8871151545811440 zEhaa zEiaa
theorem zEkaa : CheckedE 9045015686107443 9217436618207628 := .leaf (by decide +kernel)
theorem zElaa : CheckedE 9217436618207628 9387247663151998 := .leaf (by decide +kernel)
theorem zEmaa : CheckedE 9387247663151998 9526462870408635 := .leaf (by decide +kernel)
theorem zEnaa : CheckedE 9217436618207628 9526462870408635 := .cut 9387247663151998 zElaa zEmaa
theorem zEoaa : CheckedE 9045015686107443 9526462870408635 := .cut 9217436618207628 zEkaa zEnaa
theorem zEpaa : CheckedE 8697117450344081 9526462870408635 := .cut 9045015686107443 zEjaa zEoaa
theorem zEqaa : CheckedE 8198799550894344 9526462870408635 := .cut 8697117450344081 zEgaa zEpaa
theorem zEraa : CheckedE 9526462870408635 9537593969133376 := .leaf (by decide +kernel)
theorem zEsaa : CheckedE 9537593969133376 9593640790446622 := .leaf (by decide +kernel)
theorem zEtaa : CheckedE 9526462870408635 9593640790446622 := .cut 9537593969133376 zEraa zEsaa
theorem zEuaa : CheckedE 9593640790446622 9706938563999764 := .leaf (by decide +kernel)
theorem zEvaa : CheckedE 9706938563999764 9842254166593017 := .leaf (by decide +kernel)
theorem zEwaa : CheckedE 9593640790446622 9842254166593017 := .cut 9706938563999764 zEuaa zEvaa
theorem zExaa : CheckedE 9526462870408635 9842254166593017 := .cut 9593640790446622 zEtaa zEwaa
theorem zEyaa : CheckedE 9842254166593017 9979419787190474 := .leaf (by decide +kernel)
theorem zEzaa : CheckedE 9979419787190474 10110758547928564 := .leaf (by decide +kernel)
theorem zEAaa : CheckedE 9842254166593017 10110758547928564 := .cut 9979419787190474 zEyaa zEzaa
theorem zEBaa : CheckedE 10110758547928564 10232157119255322 := .leaf (by decide +kernel)
theorem zECaa : CheckedE 10232157119255322 10340692658366304 := .leaf (by decide +kernel)
theorem zEDaa : CheckedE 10340692658366304 10434336358370748 := .leaf (by decide +kernel)
theorem zEEaa : CheckedE 10232157119255322 10434336358370748 := .cut 10340692658366304 zECaa zEDaa
theorem zEFaa : CheckedE 10110758547928564 10434336358370748 := .cut 10232157119255322 zEBaa zEEaa
theorem zEGaa : CheckedE 9842254166593017 10434336358370748 := .cut 10110758547928564 zEAaa zEFaa
theorem zEHaa : CheckedE 9526462870408635 10434336358370748 := .cut 9842254166593017 zExaa zEGaa
theorem zEIaa : CheckedE 8198799550894344 10434336358370748 := .cut 9526462870408635 zEqaa zEHaa
theorem zEJaa : CheckedE 10434336358370748 10511976496362712 := .leaf (by decide +kernel)
theorem zEKaa : CheckedE 10511976496362712 10573542699536026 := .leaf (by decide +kernel)
theorem zELaa : CheckedE 10434336358370748 10573542699536026 := .cut 10511976496362712 zEJaa zEKaa
theorem zEMaa : CheckedE 10573542699536026 10619957844897156 := .leaf (by decide +kernel)
theorem zENaa : CheckedE 10619957844897156 10652978775947528 := .leaf (by decide +kernel)
theorem zEOaa : CheckedE 10573542699536026 10652978775947528 := .cut 10619957844897156 zEMaa zENaa
theorem zEPaa : CheckedE 10434336358370748 10652978775947528 := .cut 10573542699536026 zELaa zEOaa
theorem zEQaa : CheckedE 10652978775947528 10674858367468696 := .leaf (by decide +kernel)
theorem zERaa : CheckedE 10674858367468696 10688116459791824 := .leaf (by decide +kernel)
theorem zESaa : CheckedE 10652978775947528 10688116459791824 := .cut 10674858367468696 zEQaa zERaa
theorem zETaa : CheckedE 10688116459791824 10695276347540543 := .leaf (by decide +kernel)
theorem zEUaa : CheckedE 10695276347540543 10698559128105016 := .leaf (by decide +kernel)
theorem zEVaa : CheckedE 10698559128105016 10699719642328003 := .leaf (by decide +kernel)
theorem zEWaa : CheckedE 10695276347540543 10699719642328003 := .cut 10698559128105016 zEUaa zEVaa
theorem zEXaa : CheckedE 10688116459791824 10699719642328003 := .cut 10695276347540543 zETaa zEWaa
theorem zEYaa : CheckedE 10652978775947528 10699719642328003 := .cut 10688116459791824 zESaa zEXaa
theorem zEZaa : CheckedE 10434336358370748 10699719642328003 := .cut 10652978775947528 zEPaa zEYaa
theorem zEaba : CheckedE 10699719642328003 10699977329751293 := .leaf (by decide +kernel)
theorem zEbba : CheckedE 10699977329751293 10750065322653286 := .leaf (by decide +kernel)
theorem zEcba : CheckedE 10699719642328003 10750065322653286 := .cut 10699977329751293 zEaba zEbba
theorem zEdba : CheckedE 10750065322653286 10786041610523807 := .leaf (by decide +kernel)
theorem zEeba : CheckedE 10786041610523807 10797749713973855 := .leaf (by decide +kernel)
theorem zEfba : CheckedE 10750065322653286 10797749713973855 := .cut 10786041610523807 zEdba zEeba
theorem zEgba : CheckedE 10699719642328003 10797749713973855 := .cut 10750065322653286 zEcba zEfba
theorem zEhba : CheckedE 10797749713973855 10799877810413932 := .leaf (by decide +kernel)
theorem zEiba : CheckedE 10799877810413932 10823419877282283 := .leaf (by decide +kernel)
theorem zEjba : CheckedE 10797749713973855 10823419877282283 := .cut 10799877810413932 zEhba zEiba
theorem zEkba : CheckedE 10823419877282283 10829009393891038 := .leaf (by decide +kernel)
theorem zElba : CheckedE 10829009393891038 10850810692070106 := .leaf (by decide +kernel)
theorem zEmba : CheckedE 10850810692070106 10900000000000000 := .leaf (by decide +kernel)
theorem zEnba : CheckedE 10829009393891038 10900000000000000 := .cut 10850810692070106 zElba zEmba
theorem zEoba : CheckedE 10823419877282283 10900000000000000 := .cut 10829009393891038 zEkba zEnba
theorem zEpba : CheckedE 10797749713973855 10900000000000000 := .cut 10823419877282283 zEjba zEoba
theorem zEqba : CheckedE 10699719642328003 10900000000000000 := .cut 10797749713973855 zEgba zEpba
theorem zErba : CheckedE 10434336358370748 10900000000000000 := .cut 10699719642328003 zEZaa zEqba
theorem treeE0_1 : CheckedE 8198799550894344 10900000000000000 := .cut 10434336358370748 zEIaa zErba

end Twelve.Ang
end

