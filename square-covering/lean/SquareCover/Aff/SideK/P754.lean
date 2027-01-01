import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2179 : run (boxR T) 60 1835008 1835008 262144 262144 81920 90112 0xc3b038301ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2180 : run (boxR T) 60 262144 262144 262144 262144 90112 98304 0x20c907041e0c38130e41c20c93b041c1304e01c09390827810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2181 : run (boxR T) 60 131072 786432 131072 262144 90112 98304 0x10704021e0079e082430e0c39c08240e039e02090380e790c30e0c390827830380e4320c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
