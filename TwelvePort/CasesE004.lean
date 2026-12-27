module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE004.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zECbd : CheckedE 7391723212734729 7396163377399003 := .leaf (by decide +kernel)
theorem zEDbd : CheckedE 7396163377399003 7398515710729440 := .leaf (by decide +kernel)
theorem zEEbd : CheckedE 7391723212734729 7398515710729440 := .cut 7396163377399003 zECbd zEDbd
theorem zEFbd : CheckedE 7398515710729440 7399566679966426 := .leaf (by decide +kernel)
theorem zEGbd : CheckedE 7399566679966426 7399922049203052 := .leaf (by decide +kernel)
theorem zEHbd : CheckedE 7398515710729440 7399922049203052 := .cut 7399566679966426 zEFbd zEGbd
theorem zEIbd : CheckedE 7391723212734729 7399922049203052 := .cut 7398515710729440 zEEbd zEHbd
theorem zEJbd : CheckedE 7399922049203052 7399994667379578 := .leaf (by decide +kernel)
theorem zEKbd : CheckedE 7399994667379578 7437157019216758 := .leaf (by decide +kernel)
theorem zELbd : CheckedE 7399922049203052 7437157019216758 := .cut 7399994667379578 zEJbd zEKbd
theorem zEMbd : CheckedE 7437157019216758 7477803341538673 := .leaf (by decide +kernel)
theorem zENbd : CheckedE 7477803341538673 7498305124233270 := .leaf (by decide +kernel)
theorem zEObd : CheckedE 7437157019216758 7498305124233270 := .cut 7477803341538673 zEMbd zENbd
theorem zEPbd : CheckedE 7399922049203052 7498305124233270 := .cut 7437157019216758 zELbd zEObd
theorem zEQbd : CheckedE 7391723212734729 7498305124233270 := .cut 7399922049203052 zEIbd zEPbd
theorem zERbd : CheckedE 7498305124233270 7530519351143040 := .leaf (by decide +kernel)
theorem zESbd : CheckedE 7530519351143040 7565627825001733 := .leaf (by decide +kernel)
theorem zETbd : CheckedE 7498305124233270 7565627825001733 := .cut 7530519351143040 zERbd zESbd
theorem zEUbd : CheckedE 7565627825001733 7595627741629032 := .leaf (by decide +kernel)
theorem zEVbd : CheckedE 7595627741629032 7620749742125034 := .leaf (by decide +kernel)
theorem zEWbd : CheckedE 7565627825001733 7620749742125034 := .cut 7595627741629032 zEUbd zEVbd
theorem zEXbd : CheckedE 7498305124233270 7620749742125034 := .cut 7565627825001733 zETbd zEWbd
theorem zEYbd : CheckedE 7620749742125034 7641333099953300 := .leaf (by decide +kernel)
theorem zEZbd : CheckedE 7641333099953300 7657805816496524 := .leaf (by decide +kernel)
theorem zEacd : CheckedE 7620749742125034 7657805816496524 := .cut 7641333099953300 zEYbd zEZbd
theorem zEbcd : CheckedE 7657805816496524 7670659039658667 := .leaf (by decide +kernel)
theorem zEccd : CheckedE 7670659039658667 7680380544872610 := .leaf (by decide +kernel)
theorem zEdcd : CheckedE 7680380544872610 7687491294291791 := .leaf (by decide +kernel)
theorem zEecd : CheckedE 7670659039658667 7687491294291791 := .cut 7680380544872610 zEccd zEdcd
theorem zEfcd : CheckedE 7657805816496524 7687491294291791 := .cut 7670659039658667 zEbcd zEecd
theorem zEgcd : CheckedE 7620749742125034 7687491294291791 := .cut 7657805816496524 zEacd zEfcd
theorem zEhcd : CheckedE 7498305124233270 7687491294291791 := .cut 7620749742125034 zEXbd zEgcd
theorem zEicd : CheckedE 7391723212734729 7687491294291791 := .cut 7498305124233270 zEQbd zEhcd
theorem zEjcd : CheckedE 7687491294291791 7692477151794691 := .leaf (by decide +kernel)
theorem zEkcd : CheckedE 7692477151794691 7695800245296378 := .leaf (by decide +kernel)
theorem zElcd : CheckedE 7687491294291791 7695800245296378 := .cut 7692477151794691 zEjcd zEkcd
theorem zEmcd : CheckedE 7695800245296378 7697875556130682 := .leaf (by decide +kernel)
theorem zEncd : CheckedE 7697875556130682 7699063185182344 := .leaf (by decide +kernel)
theorem zEocd : CheckedE 7695800245296378 7699063185182344 := .cut 7697875556130682 zEmcd zEncd
theorem zEpcd : CheckedE 7687491294291791 7699063185182344 := .cut 7695800245296378 zElcd zEocd
theorem zEqcd : CheckedE 7699063185182344 7699662218781155 := .leaf (by decide +kernel)
theorem zErcd : CheckedE 7699662218781155 7699912011111906 := .leaf (by decide +kernel)
theorem zEscd : CheckedE 7699063185182344 7699912011111906 := .cut 7699662218781155 zEqcd zErcd
theorem zEtcd : CheckedE 7699912011111906 7699987204945843 := .leaf (by decide +kernel)
theorem zEucd : CheckedE 7699987204945843 7699999440465938 := .leaf (by decide +kernel)
theorem zEvcd : CheckedE 7699999440465938 7754178323446598 := .leaf (by decide +kernel)
theorem zEwcd : CheckedE 7699987204945843 7754178323446598 := .cut 7699999440465938 zEucd zEvcd
theorem zExcd : CheckedE 7699912011111906 7754178323446598 := .cut 7699987204945843 zEtcd zEwcd
theorem zEycd : CheckedE 7699063185182344 7754178323446598 := .cut 7699912011111906 zEscd zExcd
theorem zEzcd : CheckedE 7687491294291791 7754178323446598 := .cut 7699063185182344 zEpcd zEycd
theorem zEAcd : CheckedE 7754178323446598 7786690944141533 := .leaf (by decide +kernel)
theorem zEBcd : CheckedE 7786690944141533 7797779843338509 := .leaf (by decide +kernel)
theorem zECcd : CheckedE 7754178323446598 7797779843338509 := .cut 7786690944141533 zEAcd zEBcd
theorem zEDcd : CheckedE 7797779843338509 7799872548191844 := .leaf (by decide +kernel)
theorem zEEcd : CheckedE 7799872548191844 7906011922471928 := .leaf (by decide +kernel)
theorem zEFcd : CheckedE 7797779843338509 7906011922471928 := .cut 7799872548191844 zEDcd zEEcd
theorem zEGcd : CheckedE 7754178323446598 7906011922471928 := .cut 7797779843338509 zECcd zEFcd
theorem zEHcd : CheckedE 7906011922471928 8021272649229206 := .leaf (by decide +kernel)
theorem zEIcd : CheckedE 8021272649229206 8111207532704855 := .leaf (by decide +kernel)
theorem zEJcd : CheckedE 7906011922471928 8111207532704855 := .cut 8021272649229206 zEHcd zEIcd
theorem zEKcd : CheckedE 8111207532704855 8166538564530692 := .leaf (by decide +kernel)
theorem zELcd : CheckedE 8166538564530692 8191353775825627 := .leaf (by decide +kernel)
theorem zEMcd : CheckedE 8191353775825627 8198799550894344 := .leaf (by decide +kernel)
theorem zENcd : CheckedE 8166538564530692 8198799550894344 := .cut 8191353775825627 zELcd zEMcd
theorem zEOcd : CheckedE 8111207532704855 8198799550894344 := .cut 8166538564530692 zEKcd zENcd
theorem zEPcd : CheckedE 7906011922471928 8198799550894344 := .cut 8111207532704855 zEJcd zEOcd
theorem zEQcd : CheckedE 7754178323446598 8198799550894344 := .cut 7906011922471928 zEGcd zEPcd
theorem zERcd : CheckedE 7687491294291791 8198799550894344 := .cut 7754178323446598 zEzcd zEQcd
theorem treeE4_1 : CheckedE 7391723212734729 8198799550894344 := .cut 7687491294291791 zEicd zERcd

end Twelve.Ang
end

