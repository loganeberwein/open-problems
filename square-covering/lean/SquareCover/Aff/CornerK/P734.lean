import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1958 : run (boxR T) 60 1179648 1310720 131072 262144 65536 73728 0x210870c078041e43041e01079e08413041c84e01c079c1304321e01079041c10780870c3841e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1959 : run (boxR T) 60 1441792 1310720 131072 262144 65536 73728 0x7041e0841304e01c079c2104c1380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1960 : run (boxR T) 60 1310720 1835008 262144 262144 65536 73728 0x3041e0c107b08421c1070e0107904c38041e78210870c38041e430e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
