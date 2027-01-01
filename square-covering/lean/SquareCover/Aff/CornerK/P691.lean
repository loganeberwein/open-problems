import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1847 : run (boxS T true true) 60 7667712 8257536 589824 1179648 57344 65536 0x107041e04c13b041c107813041ee0c382c3041e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1848 : run (boxS T true true) 60 8847360 8257536 589824 1179648 57344 65536 0x107041e041c107b041c107810704ee041c1078107041ec1070e041cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1849 : run (boxR T) 60 131072 131072 131072 131072 65536 73728 0x72104c13809304e7041c38107041e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
