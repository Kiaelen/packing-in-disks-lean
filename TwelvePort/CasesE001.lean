module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE001.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEuNa : CheckedE 6051045210089136 6077592882217774 := .leaf (by decide +kernel)
theorem zEvNa : CheckedE 6077592882217774 6104322032573853 := .leaf (by decide +kernel)
theorem zEwNa : CheckedE 6051045210089136 6104322032573853 := .cut 6077592882217774 zEuNa zEvNa
theorem zExNa : CheckedE 6104322032573853 6131155593673510 := .leaf (by decide +kernel)
theorem zEyNa : CheckedE 6131155593673510 6158041564072189 := .leaf (by decide +kernel)
theorem zEzNa : CheckedE 6104322032573853 6158041564072189 := .cut 6131155593673510 zExNa zEyNa
theorem zEANa : CheckedE 6051045210089136 6158041564072189 := .cut 6104322032573853 zEwNa zEzNa
theorem zEBNa : CheckedE 6158041564072189 6184822511148997 := .leaf (by decide +kernel)
theorem zECNa : CheckedE 6184822511148997 6211315772270877 := .leaf (by decide +kernel)
theorem zEDNa : CheckedE 6158041564072189 6211315772270877 := .cut 6184822511148997 zEBNa zECNa
theorem zEENa : CheckedE 6211315772270877 6237576182464927 := .leaf (by decide +kernel)
theorem zEFNa : CheckedE 6237576182464927 6262964664976751 := .leaf (by decide +kernel)
theorem zEGNa : CheckedE 6262964664976751 6286568019811962 := .leaf (by decide +kernel)
theorem zEHNa : CheckedE 6237576182464927 6286568019811962 := .cut 6262964664976751 zEFNa zEGNa
theorem zEINa : CheckedE 6211315772270877 6286568019811962 := .cut 6237576182464927 zEENa zEHNa
theorem zEJNa : CheckedE 6158041564072189 6286568019811962 := .cut 6211315772270877 zEDNa zEINa
theorem zEKNa : CheckedE 6051045210089136 6286568019811962 := .cut 6158041564072189 zEANa zEJNa
theorem zELNa : CheckedE 6286568019811962 6307013503931912 := .leaf (by decide +kernel)
theorem zEMNa : CheckedE 6307013503931912 6338001190801211 := .leaf (by decide +kernel)
theorem zENNa : CheckedE 6286568019811962 6338001190801211 := .cut 6307013503931912 zELNa zEMNa
theorem zEONa : CheckedE 6338001190801211 6367021885828218 := .leaf (by decide +kernel)
theorem zEPNa : CheckedE 6367021885828218 6391890694310832 := .leaf (by decide +kernel)
theorem zEQNa : CheckedE 6338001190801211 6391890694310832 := .cut 6367021885828218 zEONa zEPNa
theorem zERNa : CheckedE 6286568019811962 6391890694310832 := .cut 6338001190801211 zENNa zEQNa
theorem zESNa : CheckedE 6391890694310832 6417803798462148 := .leaf (by decide +kernel)
theorem zETNa : CheckedE 6417803798462148 6474185044603877 := .leaf (by decide +kernel)
theorem zEUNa : CheckedE 6391890694310832 6474185044603877 := .cut 6417803798462148 zESNa zETNa
theorem zEVNa : CheckedE 6474185044603877 6531447247716570 := .leaf (by decide +kernel)
theorem zEWNa : CheckedE 6531447247716570 6589268652031534 := .leaf (by decide +kernel)
theorem zEXNa : CheckedE 6589268652031534 6647315921207103 := .leaf (by decide +kernel)
theorem zEYNa : CheckedE 6531447247716570 6647315921207103 := .cut 6589268652031534 zEWNa zEXNa
theorem zEZNa : CheckedE 6474185044603877 6647315921207103 := .cut 6531447247716570 zEVNa zEYNa
theorem zEaOa : CheckedE 6391890694310832 6647315921207103 := .cut 6474185044603877 zEUNa zEZNa
theorem zEbOa : CheckedE 6286568019811962 6647315921207103 := .cut 6391890694310832 zERNa zEaOa
theorem zEcOa : CheckedE 6051045210089136 6647315921207103 := .cut 6286568019811962 zEKNa zEbOa
theorem zEdOa : CheckedE 6647315921207103 6705164786630605 := .leaf (by decide +kernel)
theorem zEeOa : CheckedE 6705164786630605 6761912037917623 := .leaf (by decide +kernel)
theorem zEfOa : CheckedE 6647315921207103 6761912037917623 := .cut 6705164786630605 zEdOa zEeOa
theorem zEgOa : CheckedE 6761912037917623 6815555923899881 := .leaf (by decide +kernel)
theorem zEhOa : CheckedE 6815555923899881 6875905295629921 := .leaf (by decide +kernel)
theorem zEiOa : CheckedE 6761912037917623 6875905295629921 := .cut 6815555923899881 zEgOa zEhOa
theorem zEjOa : CheckedE 6647315921207103 6875905295629921 := .cut 6761912037917623 zEfOa zEiOa
theorem zEkOa : CheckedE 6875905295629921 6935046501226693 := .leaf (by decide +kernel)
theorem zElOa : CheckedE 6935046501226693 6992541686941131 := .leaf (by decide +kernel)
theorem zEmOa : CheckedE 6875905295629921 6992541686941131 := .cut 6935046501226693 zEkOa zElOa
theorem zEnOa : CheckedE 6992541686941131 7047931336069345 := .leaf (by decide +kernel)
theorem zEoOa : CheckedE 7047931336069345 7100724595394673 := .leaf (by decide +kernel)
theorem zEpOa : CheckedE 7100724595394673 7150398721722752 := .leaf (by decide +kernel)
theorem zEqOa : CheckedE 7047931336069345 7150398721722752 := .cut 7100724595394673 zEoOa zEpOa
theorem zErOa : CheckedE 6992541686941131 7150398721722752 := .cut 7047931336069345 zEnOa zEqOa
theorem zEsOa : CheckedE 6875905295629921 7150398721722752 := .cut 6992541686941131 zEmOa zErOa
theorem zEtOa : CheckedE 6647315921207103 7150398721722752 := .cut 6875905295629921 zEjOa zEsOa
theorem zEuOa : CheckedE 7150398721722752 7196483116265401 := .leaf (by decide +kernel)
theorem zEvOa : CheckedE 7196483116265401 7238449618131629 := .leaf (by decide +kernel)
theorem zEwOa : CheckedE 7150398721722752 7238449618131629 := .cut 7196483116265401 zEuOa zEvOa
theorem zExOa : CheckedE 7238449618131629 7275846525312226 := .leaf (by decide +kernel)
theorem zEyOa : CheckedE 7275846525312226 7308203614923561 := .leaf (by decide +kernel)
theorem zEzOa : CheckedE 7238449618131629 7308203614923561 := .cut 7275846525312226 zExOa zEyOa
theorem zEAOa : CheckedE 7150398721722752 7308203614923561 := .cut 7238449618131629 zEwOa zEzOa
theorem zEBOa : CheckedE 7308203614923561 7335188922079887 := .leaf (by decide +kernel)
theorem zECOa : CheckedE 7335188922079887 7356679662300573 := .leaf (by decide +kernel)
theorem zEDOa : CheckedE 7308203614923561 7356679662300573 := .cut 7335188922079887 zEBOa zECOa
theorem zEEOa : CheckedE 7356679662300573 7372860678619077 := .leaf (by decide +kernel)
theorem zEFOa : CheckedE 7372860678619077 7384269559265521 := .leaf (by decide +kernel)
theorem zEGOa : CheckedE 7384269559265521 7391723212734729 := .leaf (by decide +kernel)
theorem zEHOa : CheckedE 7372860678619077 7391723212734729 := .cut 7384269559265521 zEFOa zEGOa
theorem zEIOa : CheckedE 7356679662300573 7391723212734729 := .cut 7372860678619077 zEEOa zEHOa
theorem zEJOa : CheckedE 7308203614923561 7391723212734729 := .cut 7356679662300573 zEDOa zEIOa
theorem zEKOa : CheckedE 7150398721722752 7391723212734729 := .cut 7308203614923561 zEAOa zEJOa
theorem zELOa : CheckedE 6647315921207103 7391723212734729 := .cut 7150398721722752 zEtOa zEKOa
theorem treeE1_1 : CheckedE 6051045210089136 7391723212734729 := .cut 6647315921207103 zEcOa zELOa

end Twelve.Ang
end

