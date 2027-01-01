import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1852 : run (boxR T) 60 393216 393216 131072 131072 65536 73728 0x130824209e030e41c024e0c21390827901c09078130824209e704c0c393830e04c39070c3830e4e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1853 : run (boxR T) 60 131072 655360 131072 131072 65536 73728 0x107041e01c087901c3813024e702039c0c3830e7808701e430830e40e039e03830e4c30e0c390380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
