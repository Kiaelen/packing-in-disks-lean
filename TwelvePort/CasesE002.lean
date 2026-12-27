module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE002.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEOAb : CheckedE 5060298490505081 5063183703113141 := .leaf (by decide +kernel)
theorem zEPAb : CheckedE 5063183703113141 5066204160062203 := .leaf (by decide +kernel)
theorem zEQAb : CheckedE 5060298490505081 5066204160062203 := .cut 5063183703113141 zEOAb zEPAb
theorem zERAb : CheckedE 5066204160062203 5069366200930752 := .leaf (by decide +kernel)
theorem zESAb : CheckedE 5069366200930752 5072676462465014 := .leaf (by decide +kernel)
theorem zETAb : CheckedE 5066204160062203 5072676462465014 := .cut 5069366200930752 zERAb zESAb
theorem zEUAb : CheckedE 5060298490505081 5072676462465014 := .cut 5066204160062203 zEQAb zETAb
theorem zEVAb : CheckedE 5072676462465014 5076138659831414 := .leaf (by decide +kernel)
theorem zEWAb : CheckedE 5076138659831414 5079763147699364 := .leaf (by decide +kernel)
theorem zEXAb : CheckedE 5072676462465014 5079763147699364 := .cut 5076138659831414 zEVAb zEWAb
theorem zEYAb : CheckedE 5079763147699364 5083553993897189 := .leaf (by decide +kernel)
theorem zEZAb : CheckedE 5083553993897189 5087522536010537 := .leaf (by decide +kernel)
theorem zEaBb : CheckedE 5087522536010537 5091673228006040 := .leaf (by decide +kernel)
theorem zEbBb : CheckedE 5083553993897189 5091673228006040 := .cut 5087522536010537 zEZAb zEaBb
theorem zEcBb : CheckedE 5079763147699364 5091673228006040 := .cut 5083553993897189 zEYAb zEbBb
theorem zEdBb : CheckedE 5072676462465014 5091673228006040 := .cut 5079763147699364 zEXAb zEcBb
theorem zEeBb : CheckedE 5060298490505081 5091673228006040 := .cut 5072676462465014 zEUAb zEdBb
theorem zEfBb : CheckedE 5091673228006040 5096014430278679 := .leaf (by decide +kernel)
theorem zEgBb : CheckedE 5096014430278679 5100554886952502 := .leaf (by decide +kernel)
theorem zEhBb : CheckedE 5091673228006040 5100554886952502 := .cut 5096014430278679 zEfBb zEgBb
theorem zEiBb : CheckedE 5100554886952502 5105303743493188 := .leaf (by decide +kernel)
theorem zEjBb : CheckedE 5105303743493188 5110270565129002 := .leaf (by decide +kernel)
theorem zEkBb : CheckedE 5100554886952502 5110270565129002 := .cut 5105303743493188 zEiBb zEjBb
theorem zElBb : CheckedE 5091673228006040 5110270565129002 := .cut 5100554886952502 zEhBb zEkBb
theorem zEmBb : CheckedE 5110270565129002 5115465356117240 := .leaf (by decide +kernel)
theorem zEnBb : CheckedE 5115465356117240 5120893506856902 := .leaf (by decide +kernel)
theorem zEoBb : CheckedE 5110270565129002 5120893506856902 := .cut 5115465356117240 zEmBb zEnBb
theorem zEpBb : CheckedE 5120893506856902 5126565500305571 := .leaf (by decide +kernel)
theorem zEqBb : CheckedE 5126565500305571 5132492290334940 := .leaf (by decide +kernel)
theorem zErBb : CheckedE 5132492290334940 5138685322885158 := .leaf (by decide +kernel)
theorem zEsBb : CheckedE 5126565500305571 5138685322885158 := .cut 5132492290334940 zEqBb zErBb
theorem zEtBb : CheckedE 5120893506856902 5138685322885158 := .cut 5126565500305571 zEpBb zEsBb
theorem zEuBb : CheckedE 5110270565129002 5138685322885158 := .cut 5120893506856902 zEoBb zEtBb
theorem zEvBb : CheckedE 5091673228006040 5138685322885158 := .cut 5110270565129002 zElBb zEuBb
theorem zEwBb : CheckedE 5060298490505081 5138685322885158 := .cut 5091673228006040 zEeBb zEvBb
theorem zExBb : CheckedE 5138685322885158 5145156558069467 := .leaf (by decide +kernel)
theorem zEyBb : CheckedE 5145156558069467 5151918493271820 := .leaf (by decide +kernel)
theorem zEzBb : CheckedE 5138685322885158 5151918493271820 := .cut 5145156558069467 zExBb zEyBb
theorem zEABb : CheckedE 5151918493271820 5158977583829744 := .leaf (by decide +kernel)
theorem zEBBb : CheckedE 5158977583829744 5166346888328201 := .leaf (by decide +kernel)
theorem zECBb : CheckedE 5151918493271820 5166346888328201 := .cut 5158977583829744 zEABb zEBBb
theorem zEDBb : CheckedE 5138685322885158 5166346888328201 := .cut 5151918493271820 zEzBb zECBb
theorem zEEBb : CheckedE 5166346888328201 5174040039215749 := .leaf (by decide +kernel)
theorem zEFBb : CheckedE 5174040039215749 5182071268023158 := .leaf (by decide +kernel)
theorem zEGBb : CheckedE 5166346888328201 5182071268023158 := .cut 5174040039215749 zEEBb zEFBb
theorem zEHBb : CheckedE 5182071268023158 5190447588693385 := .leaf (by decide +kernel)
theorem zEIBb : CheckedE 5190447588693385 5199167469391101 := .leaf (by decide +kernel)
theorem zEJBb : CheckedE 5199167469391101 5208253516954052 := .leaf (by decide +kernel)
theorem zEKBb : CheckedE 5190447588693385 5208253516954052 := .cut 5199167469391101 zEIBb zEJBb
theorem zELBb : CheckedE 5182071268023158 5208253516954052 := .cut 5190447588693385 zEHBb zEKBb
theorem zEMBb : CheckedE 5166346888328201 5208253516954052 := .cut 5182071268023158 zEGBb zELBb
theorem zENBb : CheckedE 5138685322885158 5208253516954052 := .cut 5166346888328201 zEDBb zEMBb
theorem zEOBb : CheckedE 5208253516954052 5217747726809869 := .leaf (by decide +kernel)
theorem zEPBb : CheckedE 5217747726809869 5227686977752677 := .leaf (by decide +kernel)
theorem zEQBb : CheckedE 5208253516954052 5227686977752677 := .cut 5217747726809869 zEOBb zEPBb
theorem zERBb : CheckedE 5227686977752677 5238092131083428 := .leaf (by decide +kernel)
theorem zESBb : CheckedE 5238092131083428 5249005348541656 := .leaf (by decide +kernel)
theorem zETBb : CheckedE 5227686977752677 5249005348541656 := .cut 5238092131083428 zERBb zESBb
theorem zEUBb : CheckedE 5208253516954052 5249005348541656 := .cut 5227686977752677 zEQBb zETBb
theorem zEVBb : CheckedE 5249005348541656 5260440780507162 := .leaf (by decide +kernel)
theorem zEWBb : CheckedE 5260440780507162 5272434583174108 := .leaf (by decide +kernel)
theorem zEXBb : CheckedE 5249005348541656 5272434583174108 := .cut 5260440780507162 zEVBb zEWBb
theorem zEYBb : CheckedE 5272434583174108 5285002308038983 := .leaf (by decide +kernel)
theorem zEZBb : CheckedE 5285002308038983 5298171418175711 := .leaf (by decide +kernel)
theorem zEaCb : CheckedE 5298171418175711 5311957830350097 := .leaf (by decide +kernel)
theorem zEbCb : CheckedE 5285002308038983 5311957830350097 := .cut 5298171418175711 zEZBb zEaCb
theorem zEcCb : CheckedE 5272434583174108 5311957830350097 := .cut 5285002308038983 zEYBb zEbCb
theorem zEdCb : CheckedE 5249005348541656 5311957830350097 := .cut 5272434583174108 zEXBb zEcCb
theorem zEeCb : CheckedE 5208253516954052 5311957830350097 := .cut 5249005348541656 zEUBb zEdCb
theorem zEfCb : CheckedE 5138685322885158 5311957830350097 := .cut 5208253516954052 zENBb zEeCb
theorem treeE2_1 : CheckedE 5060298490505081 5311957830350097 := .cut 5138685322885158 zEwBb zEfCb

end Twelve.Ang
end

