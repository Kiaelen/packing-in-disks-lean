module
public import Y1222Support000
public import Y1222Support001
public import Y1222Support002
public import Y1222Support003
public import Y1222Support004
public import Y1222Support005
public import Y1222Support006
public import Y1222Support007

@[expose] public section

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem AY_0_757 : ArgSpan args 0 757 := mergeArgs Y_0_193 Y_193_757
theorem AY_757_2002 : ArgSpan args 757 2002 := mergeArgs Y_757_1401 Y_1401_2002
theorem AY_0_2002 : ArgSpan args 0 2002 := mergeArgs AY_0_757 AY_757_2002
theorem AY_2002_3533 : ArgSpan args 2002 3533 := mergeArgs Y_2002_2597 Y_2597_3533
theorem AY_3533_5151 : ArgSpan args 3533 5151 := mergeArgs Y_3533_4533 Y_4533_5151
theorem AY_2002_5151 : ArgSpan args 2002 5151 := mergeArgs AY_2002_3533 AY_3533_5151
theorem AY_0_5151 : ArgSpan args 0 5151 := mergeArgs AY_0_2002 AY_2002_5151
theorem compact : ArgSpan args 0 argCount := AY_0_5151

end ElevenPilot.Path.C1222
