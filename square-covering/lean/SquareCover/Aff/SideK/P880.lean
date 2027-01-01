import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2555 : run (boxR T) 60 1572864 524288 524288 524288 212992 221184 0x30e0c381304ec30e04c13bb0c38204c13b081304eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2556 : run (boxR T) 60 262144 1572864 262144 524288 212992 221184 0xe03b041c381070ee01c38320c39308240e0139ec130e0430e00e4c10279c0320c9c38327bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2557 : run (boxR T) 60 786432 1572864 262144 524288 212992 221184 0x302e0c00e780902708420c39ec0c3830e70321e030e0c39c0e0c390c87bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
