module

public import TwelvePort.Arithmetic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- CasesE007.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem zEKpf : CheckedE 4787856899530900 4797628733752681 := .leaf (by decide +kernel)
theorem zELpf : CheckedE 4797628733752681 4807014084296743 := .leaf (by decide +kernel)
theorem zEMpf : CheckedE 4787856899530900 4807014084296743 := .cut 4797628733752681 zEKpf zELpf
theorem zENpf : CheckedE 4807014084296743 4816307781026897 := .leaf (by decide +kernel)
theorem zEOpf : CheckedE 4816307781026897 4825138608095685 := .leaf (by decide +kernel)
theorem zEPpf : CheckedE 4807014084296743 4825138608095685 := .cut 4816307781026897 zENpf zEOpf
theorem zEQpf : CheckedE 4787856899530900 4825138608095685 := .cut 4807014084296743 zEMpf zEPpf
theorem zERpf : CheckedE 4825138608095685 4833529618581944 := .leaf (by decide +kernel)
theorem zESpf : CheckedE 4833529618581944 4841506814586213 := .leaf (by decide +kernel)
theorem zETpf : CheckedE 4825138608095685 4841506814586213 := .cut 4833529618581944 zERpf zESpf
theorem zEUpf : CheckedE 4841506814586213 4849086708836361 := .leaf (by decide +kernel)
theorem zEVpf : CheckedE 4849086708836361 4856292789942334 := .leaf (by decide +kernel)
theorem zEWpf : CheckedE 4841506814586213 4856292789942334 := .cut 4849086708836361 zEUpf zEVpf
theorem zEXpf : CheckedE 4825138608095685 4856292789942334 := .cut 4841506814586213 zETpf zEWpf
theorem zEYpf : CheckedE 4787856899530900 4856292789942334 := .cut 4825138608095685 zEQpf zEXpf
theorem zEZpf : CheckedE 4856292789942334 4863147011619302 := .leaf (by decide +kernel)
theorem zEaqf : CheckedE 4863147011619302 4869663207715519 := .leaf (by decide +kernel)
theorem zEbqf : CheckedE 4856292789942334 4869663207715519 := .cut 4863147011619302 zEZpf zEaqf
theorem zEcqf : CheckedE 4869663207715519 4875858048437848 := .leaf (by decide +kernel)
theorem zEdqf : CheckedE 4875858048437848 4881750406703030 := .leaf (by decide +kernel)
theorem zEeqf : CheckedE 4869663207715519 4881750406703030 := .cut 4875858048437848 zEcqf zEdqf
theorem zEfqf : CheckedE 4856292789942334 4881750406703030 := .cut 4869663207715519 zEbqf zEeqf
theorem zEgqf : CheckedE 4881750406703030 4887352175034234 := .leaf (by decide +kernel)
theorem zEhqf : CheckedE 4887352175034234 4892677684282697 := .leaf (by decide +kernel)
theorem zEiqf : CheckedE 4881750406703030 4892677684282697 := .cut 4887352175034234 zEgqf zEhqf
theorem zEjqf : CheckedE 4892677684282697 4897732757514635 := .leaf (by decide +kernel)
theorem zEkqf : CheckedE 4897732757514635 4902533596106488 := .leaf (by decide +kernel)
theorem zElqf : CheckedE 4902533596106488 4907153934419250 := .leaf (by decide +kernel)
theorem zEmqf : CheckedE 4897732757514635 4907153934419250 := .cut 4902533596106488 zEkqf zElqf
theorem zEnqf : CheckedE 4892677684282697 4907153934419250 := .cut 4897732757514635 zEjqf zEmqf
theorem zEoqf : CheckedE 4881750406703030 4907153934419250 := .cut 4892677684282697 zEiqf zEnqf
theorem zEpqf : CheckedE 4856292789942334 4907153934419250 := .cut 4881750406703030 zEfqf zEoqf
theorem zEqqf : CheckedE 4787856899530900 4907153934419250 := .cut 4856292789942334 zEYpf zEpqf
theorem zErqf : CheckedE 4907153934419250 4911550926299900 := .leaf (by decide +kernel)
theorem zEsqf : CheckedE 4911550926299900 4915735368280068 := .leaf (by decide +kernel)
theorem zEtqf : CheckedE 4907153934419250 4915735368280068 := .cut 4911550926299900 zErqf zEsqf
theorem zEuqf : CheckedE 4915735368280068 4919719578173293 := .leaf (by decide +kernel)
theorem zEvqf : CheckedE 4919719578173293 4923511191982810 := .leaf (by decide +kernel)
theorem zEwqf : CheckedE 4915735368280068 4923511191982810 := .cut 4919719578173293 zEuqf zEvqf
theorem zExqf : CheckedE 4907153934419250 4923511191982810 := .cut 4915735368280068 zEtqf zEwqf
theorem zEyqf : CheckedE 4923511191982810 4927121371147143 := .leaf (by decide +kernel)
theorem zEzqf : CheckedE 4927121371147143 4930558797597555 := .leaf (by decide +kernel)
theorem zEAqf : CheckedE 4923511191982810 4930558797597555 := .cut 4927121371147143 zEyqf zEzqf
theorem zEBqf : CheckedE 4930558797597555 4933831737821335 := .leaf (by decide +kernel)
theorem zECqf : CheckedE 4933831737821335 4936948062741436 := .leaf (by decide +kernel)
theorem zEDqf : CheckedE 4936948062741436 4939916788287877 := .leaf (by decide +kernel)
theorem zEEqf : CheckedE 4933831737821335 4939916788287877 := .cut 4936948062741436 zECqf zEDqf
theorem zEFqf : CheckedE 4930558797597555 4939916788287877 := .cut 4933831737821335 zEBqf zEEqf
theorem zEGqf : CheckedE 4923511191982810 4939916788287877 := .cut 4930558797597555 zEAqf zEFqf
theorem zEHqf : CheckedE 4907153934419250 4939916788287877 := .cut 4923511191982810 zExqf zEGqf
theorem zEIqf : CheckedE 4939916788287877 4942743455678285 := .leaf (by decide +kernel)
theorem zEJqf : CheckedE 4942743455678285 4945436242826080 := .leaf (by decide +kernel)
theorem zEKqf : CheckedE 4939916788287877 4945436242826080 := .cut 4942743455678285 zEIqf zEJqf
theorem zELqf : CheckedE 4945436242826080 4948000175901371 := .leaf (by decide +kernel)
theorem zEMqf : CheckedE 4948000175901371 4950000000000000 := .leaf (by decide +kernel)
theorem zENqf : CheckedE 4945436242826080 4950000000000000 := .cut 4948000175901371 zELqf zEMqf
theorem zEOqf : CheckedE 4939916788287877 4950000000000000 := .cut 4945436242826080 zEKqf zENqf
theorem zEPqf : CheckedE 4950000000000000 5050000000000000 := .leaf (by decide +kernel)
theorem zEQqf : CheckedE 5050000000000000 5052399902343750 := .leaf (by decide +kernel)
theorem zERqf : CheckedE 4950000000000000 5052399902343750 := .cut 5050000000000000 zEPqf zEQqf
theorem zESqf : CheckedE 5052399902343750 5054912300109863 := .leaf (by decide +kernel)
theorem zETqf : CheckedE 5054912300109863 5057542466521262 := .leaf (by decide +kernel)
theorem zEUqf : CheckedE 5057542466521262 5060298490505081 := .leaf (by decide +kernel)
theorem zEVqf : CheckedE 5054912300109863 5060298490505081 := .cut 5057542466521262 zETqf zEUqf
theorem zEWqf : CheckedE 5052399902343750 5060298490505081 := .cut 5054912300109863 zESqf zEVqf
theorem zEXqf : CheckedE 4950000000000000 5060298490505081 := .cut 5052399902343750 zERqf zEWqf
theorem zEYqf : CheckedE 4939916788287877 5060298490505081 := .cut 4950000000000000 zEOqf zEXqf
theorem zEZqf : CheckedE 4907153934419250 5060298490505081 := .cut 4939916788287877 zEHqf zEYqf
theorem treeE7_1 : CheckedE 4787856899530900 5060298490505081 := .cut 4907153934419250 zEqqf zEZqf

end Twelve.Ang
end

