module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE006.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEqCe : CheckedE 0 73281250000000 := .leaf (by decide +kernel)
theorem zErCe : CheckedE 73281250000000 299995117187500 := .leaf (by decide +kernel)
theorem zEsCe : CheckedE 0 299995117187500 := .cut 73281250000000 zEqCe zErCe
theorem zEtCe : CheckedE 299995117187500 564568428993223 := .leaf (by decide +kernel)
theorem zEuCe : CheckedE 564568428993223 678316867003444 := .leaf (by decide +kernel)
theorem zEvCe : CheckedE 299995117187500 678316867003444 := .cut 564568428993223 zEtCe zEuCe
theorem zEwCe : CheckedE 0 678316867003444 := .cut 299995117187500 zEsCe zEvCe
theorem zExCe : CheckedE 678316867003444 699019860298514 := .leaf (by decide +kernel)
theorem zEyCe : CheckedE 699019860298514 796065141369154 := .leaf (by decide +kernel)
theorem zEzCe : CheckedE 678316867003444 796065141369154 := .cut 699019860298514 zExCe zEyCe
theorem zEACe : CheckedE 796065141369154 1192586094493721 := .leaf (by decide +kernel)
theorem zEBCe : CheckedE 1192586094493721 1463838953540358 := .leaf (by decide +kernel)
theorem zECCe : CheckedE 796065141369154 1463838953540358 := .cut 1192586094493721 zEACe zEBCe
theorem zEDCe : CheckedE 678316867003444 1463838953540358 := .cut 796065141369154 zEzCe zECCe
theorem zEECe : CheckedE 0 1463838953540358 := .cut 678316867003444 zEwCe zEDCe
theorem zEFCe : CheckedE 1463838953540358 1583969003909154 := .leaf (by decide +kernel)
theorem zEGCe : CheckedE 1583969003909154 1694537922339416 := .leaf (by decide +kernel)
theorem zEHCe : CheckedE 1463838953540358 1694537922339416 := .cut 1583969003909154 zEFCe zEGCe
theorem zEICe : CheckedE 1694537922339416 1803811111256823 := .leaf (by decide +kernel)
theorem zEJCe : CheckedE 1803811111256823 1900652340692902 := .leaf (by decide +kernel)
theorem zEKCe : CheckedE 1694537922339416 1900652340692902 := .cut 1803811111256823 zEICe zEJCe
theorem zELCe : CheckedE 1463838953540358 1900652340692902 := .cut 1694537922339416 zEHCe zEKCe
theorem zEMCe : CheckedE 1900652340692902 1966899685634280 := .leaf (by decide +kernel)
theorem zENCe : CheckedE 1966899685634280 1993618585498330 := .leaf (by decide +kernel)
theorem zEOCe : CheckedE 1900652340692902 1993618585498330 := .cut 1966899685634280 zEMCe zENCe
theorem zEPCe : CheckedE 1993618585498330 1999512268610430 := .leaf (by decide +kernel)
theorem zEQCe : CheckedE 1999512268610430 2078938857425839 := .leaf (by decide +kernel)
theorem zERCe : CheckedE 2078938857425839 2190322237834946 := .leaf (by decide +kernel)
theorem zESCe : CheckedE 1999512268610430 2190322237834946 := .cut 2078938857425839 zEQCe zERCe
theorem zETCe : CheckedE 1993618585498330 2190322237834946 := .cut 1999512268610430 zEPCe zESCe
theorem zEUCe : CheckedE 1900652340692902 2190322237834946 := .cut 1993618585498330 zEOCe zETCe
theorem zEVCe : CheckedE 1463838953540358 2190322237834946 := .cut 1900652340692902 zELCe zEUCe
theorem zEWCe : CheckedE 0 2190322237834946 := .cut 1463838953540358 zEECe zEVCe
theorem zEXCe : CheckedE 2190322237834946 2302467028071068 := .leaf (by decide +kernel)
theorem zEYCe : CheckedE 2302467028071068 2412092941182745 := .leaf (by decide +kernel)
theorem zEZCe : CheckedE 2190322237834946 2412092941182745 := .cut 2302467028071068 zEXCe zEYCe
theorem zEaDe : CheckedE 2412092941182745 2559081592259240 := .leaf (by decide +kernel)
theorem zEbDe : CheckedE 2559081592259240 2681739602361645 := .leaf (by decide +kernel)
theorem zEcDe : CheckedE 2412092941182745 2681739602361645 := .cut 2559081592259240 zEaDe zEbDe
theorem zEdDe : CheckedE 2190322237834946 2681739602361645 := .cut 2412092941182745 zEZCe zEcDe
theorem zEeDe : CheckedE 2681739602361645 2796851270045638 := .leaf (by decide +kernel)
theorem zEfDe : CheckedE 2796851270045638 2900777770801350 := .leaf (by decide +kernel)
theorem zEgDe : CheckedE 2681739602361645 2900777770801350 := .cut 2796851270045638 zEeDe zEfDe
theorem zEhDe : CheckedE 2900777770801350 2995062652834608 := .leaf (by decide +kernel)
theorem zEiDe : CheckedE 2995062652834608 3081751340758739 := .leaf (by decide +kernel)
theorem zEjDe : CheckedE 3081751340758739 3162725686461306 := .leaf (by decide +kernel)
theorem zEkDe : CheckedE 2995062652834608 3162725686461306 := .cut 3081751340758739 zEiDe zEjDe
theorem zElDe : CheckedE 2900777770801350 3162725686461306 := .cut 2995062652834608 zEhDe zEkDe
theorem zEmDe : CheckedE 2681739602361645 3162725686461306 := .cut 2900777770801350 zEgDe zElDe
theorem zEnDe : CheckedE 2190322237834946 3162725686461306 := .cut 2681739602361645 zEdDe zEmDe
theorem zEoDe : CheckedE 3162725686461306 3227726577249887 := .leaf (by decide +kernel)
theorem zEpDe : CheckedE 3227726577249887 3291140532228198 := .leaf (by decide +kernel)
theorem zEqDe : CheckedE 3162725686461306 3291140532228198 := .cut 3227726577249887 zEoDe zEpDe
theorem zErDe : CheckedE 3291140532228198 3354213884909260 := .leaf (by decide +kernel)
theorem zEsDe : CheckedE 3354213884909260 3415685765744903 := .leaf (by decide +kernel)
theorem zEtDe : CheckedE 3291140532228198 3415685765744903 := .cut 3354213884909260 zErDe zEsDe
theorem zEuDe : CheckedE 3162725686461306 3415685765744903 := .cut 3291140532228198 zEqDe zEtDe
theorem zEvDe : CheckedE 3415685765744903 3475446759272130 := .leaf (by decide +kernel)
theorem zEwDe : CheckedE 3475446759272130 3533719563995698 := .leaf (by decide +kernel)
theorem zExDe : CheckedE 3415685765744903 3533719563995698 := .cut 3475446759272130 zEvDe zEwDe
theorem zEyDe : CheckedE 3533719563995698 3590740413930282 := .leaf (by decide +kernel)
theorem zEzDe : CheckedE 3590740413930282 3646814628660873 := .leaf (by decide +kernel)
theorem zEADe : CheckedE 3646814628660873 3702286483662911 := .leaf (by decide +kernel)
theorem zEBDe : CheckedE 3590740413930282 3702286483662911 := .cut 3646814628660873 zEzDe zEADe
theorem zECDe : CheckedE 3533719563995698 3702286483662911 := .cut 3590740413930282 zEyDe zEBDe
theorem zEDDe : CheckedE 3415685765744903 3702286483662911 := .cut 3533719563995698 zExDe zECDe
theorem zEEDe : CheckedE 3162725686461306 3702286483662911 := .cut 3415685765744903 zEuDe zEDDe
theorem zEFDe : CheckedE 2190322237834946 3702286483662911 := .cut 3162725686461306 zEnDe zEEDe
theorem treeE6_1 : CheckedE 0 3702286483662911 := .cut 2190322237834946 zEWCe zEFDe

end Twelve.Ang
end

