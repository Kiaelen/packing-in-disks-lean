module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE005.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEWOd : CheckedE 5311957830350097 5326390480595157 := .leaf (by decide +kernel)
theorem zEXOd : CheckedE 5326390480595157 5341485566935449 := .leaf (by decide +kernel)
theorem zEYOd : CheckedE 5311957830350097 5341485566935449 := .cut 5326390480595157 zEWOd zEXOd
theorem zEZOd : CheckedE 5341485566935449 5357273494152687 := .leaf (by decide +kernel)
theorem zEaPd : CheckedE 5357273494152687 5373755226765212 := .leaf (by decide +kernel)
theorem zEbPd : CheckedE 5341485566935449 5373755226765212 := .cut 5357273494152687 zEZOd zEaPd
theorem zEcPd : CheckedE 5311957830350097 5373755226765212 := .cut 5341485566935449 zEYOd zEbPd
theorem zEdPd : CheckedE 5373755226765212 5390912967941921 := .leaf (by decide +kernel)
theorem zEePd : CheckedE 5390912967941921 5408556621710548 := .leaf (by decide +kernel)
theorem zEfPd : CheckedE 5373755226765212 5408556621710548 := .cut 5390912967941921 zEdPd zEePd
theorem zEgPd : CheckedE 5408556621710548 5427165162794646 := .leaf (by decide +kernel)
theorem zEhPd : CheckedE 5427165162794646 5446391565594426 := .leaf (by decide +kernel)
theorem zEiPd : CheckedE 5408556621710548 5446391565594426 := .cut 5427165162794646 zEgPd zEhPd
theorem zEjPd : CheckedE 5373755226765212 5446391565594426 := .cut 5408556621710548 zEfPd zEiPd
theorem zEkPd : CheckedE 5311957830350097 5446391565594426 := .cut 5373755226765212 zEcPd zEjPd
theorem zElPd : CheckedE 5446391565594426 5466031035641856 := .leaf (by decide +kernel)
theorem zEmPd : CheckedE 5466031035641856 5485900655728904 := .leaf (by decide +kernel)
theorem zEnPd : CheckedE 5446391565594426 5485900655728904 := .cut 5466031035641856 zElPd zEmPd
theorem zEoPd : CheckedE 5485900655728904 5505692660112486 := .leaf (by decide +kernel)
theorem zEpPd : CheckedE 5505692660112486 5526489727218670 := .leaf (by decide +kernel)
theorem zEqPd : CheckedE 5485900655728904 5526489727218670 := .cut 5505692660112486 zEoPd zEpPd
theorem zErPd : CheckedE 5446391565594426 5526489727218670 := .cut 5485900655728904 zEnPd zEqPd
theorem zEsPd : CheckedE 5526489727218670 5547428961775775 := .leaf (by decide +kernel)
theorem zEtPd : CheckedE 5547428961775775 5568449990217868 := .leaf (by decide +kernel)
theorem zEuPd : CheckedE 5526489727218670 5568449990217868 := .cut 5547428961775775 zEsPd zEtPd
theorem zEvPd : CheckedE 5568449990217868 5589327320223344 := .leaf (by decide +kernel)
theorem zEwPd : CheckedE 5589327320223344 5610265814281569 := .leaf (by decide +kernel)
theorem zExPd : CheckedE 5610265814281569 5631224756087897 := .leaf (by decide +kernel)
theorem zEyPd : CheckedE 5589327320223344 5631224756087897 := .cut 5610265814281569 zEwPd zExPd
theorem zEzPd : CheckedE 5568449990217868 5631224756087897 := .cut 5589327320223344 zEvPd zEyPd
theorem zEAPd : CheckedE 5526489727218670 5631224756087897 := .cut 5568449990217868 zEuPd zEzPd
theorem zEBPd : CheckedE 5446391565594426 5631224756087897 := .cut 5526489727218670 zErPd zEAPd
theorem zECPd : CheckedE 5311957830350097 5631224756087897 := .cut 5446391565594426 zEkPd zEBPd
theorem zEDPd : CheckedE 5631224756087897 5652224633327440 := .leaf (by decide +kernel)
theorem zEEPd : CheckedE 5652224633327440 5673327049030065 := .leaf (by decide +kernel)
theorem zEFPd : CheckedE 5631224756087897 5673327049030065 := .cut 5652224633327440 zEDPd zEEPd
theorem zEGPd : CheckedE 5673327049030065 5694594327355366 := .leaf (by decide +kernel)
theorem zEHPd : CheckedE 5694594327355366 5716090062772051 := .leaf (by decide +kernel)
theorem zEIPd : CheckedE 5673327049030065 5716090062772051 := .cut 5694594327355366 zEGPd zEHPd
theorem zEJPd : CheckedE 5631224756087897 5716090062772051 := .cut 5673327049030065 zEFPd zEIPd
theorem zEKPd : CheckedE 5716090062772051 5737837701338149 := .leaf (by decide +kernel)
theorem zELPd : CheckedE 5737837701338149 5759882670900267 := .leaf (by decide +kernel)
theorem zEMPd : CheckedE 5716090062772051 5759882670900267 := .cut 5737837701338149 zEKPd zELPd
theorem zENPd : CheckedE 5759882670900267 5782250564821205 := .leaf (by decide +kernel)
theorem zEOPd : CheckedE 5782250564821205 5804967957084657 := .leaf (by decide +kernel)
theorem zEPPd : CheckedE 5804967957084657 5828040308602225 := .leaf (by decide +kernel)
theorem zEQPd : CheckedE 5782250564821205 5828040308602225 := .cut 5804967957084657 zEOPd zEPPd
theorem zERPd : CheckedE 5759882670900267 5828040308602225 := .cut 5782250564821205 zENPd zEQPd
theorem zESPd : CheckedE 5716090062772051 5828040308602225 := .cut 5759882670900267 zEMPd zERPd
theorem zETPd : CheckedE 5631224756087897 5828040308602225 := .cut 5716090062772051 zEJPd zESPd
theorem zEUPd : CheckedE 5828040308602225 5851473165612255 := .leaf (by decide +kernel)
theorem zEVPd : CheckedE 5851473165612255 5875272161013066 := .leaf (by decide +kernel)
theorem zEWPd : CheckedE 5828040308602225 5875272161013066 := .cut 5851473165612255 zEUPd zEVPd
theorem zEXPd : CheckedE 5875272161013066 5899443015717014 := .leaf (by decide +kernel)
theorem zEYPd : CheckedE 5899443015717014 5923944331325117 := .leaf (by decide +kernel)
theorem zEZPd : CheckedE 5875272161013066 5923944331325117 := .cut 5899443015717014 zEXPd zEYPd
theorem zEaQd : CheckedE 5828040308602225 5923944331325117 := .cut 5875272161013066 zEWPd zEZPd
theorem zEbQd : CheckedE 5923944331325117 5948732771725502 := .leaf (by decide +kernel)
theorem zEcQd : CheckedE 5948732771725502 5973787494200500 := .leaf (by decide +kernel)
theorem zEdQd : CheckedE 5923944331325117 5973787494200500 := .cut 5948732771725502 zEbQd zEcQd
theorem zEeQd : CheckedE 5973787494200500 5998842216675498 := .leaf (by decide +kernel)
theorem zEfQd : CheckedE 5998842216675498 6024728834232673 := .leaf (by decide +kernel)
theorem zEgQd : CheckedE 6024728834232673 6051045210089136 := .leaf (by decide +kernel)
theorem zEhQd : CheckedE 5998842216675498 6051045210089136 := .cut 6024728834232673 zEfQd zEgQd
theorem zEiQd : CheckedE 5973787494200500 6051045210089136 := .cut 5998842216675498 zEeQd zEhQd
theorem zEjQd : CheckedE 5923944331325117 6051045210089136 := .cut 5973787494200500 zEdQd zEiQd
theorem zEkQd : CheckedE 5828040308602225 6051045210089136 := .cut 5923944331325117 zEaQd zEjQd
theorem zElQd : CheckedE 5631224756087897 6051045210089136 := .cut 5828040308602225 zETPd zEkQd
theorem treeE5_1 : CheckedE 5311957830350097 6051045210089136 := .cut 5631224756087897 zECPd zElQd

end Twelve.Ang
end

