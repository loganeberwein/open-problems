import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2003 : run (boxR T) 60 1703936 393216 131072 131072 73728 81920 0xc8701e10c3830e4c30e0c393830e0c3930c3830e4e70380e430e0c3930c3830e4e0c3830e4c30e0c90c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2004 : run (boxR T) 60 1966080 131072 131072 131072 73728 81920 0x30e0c3930c3830e41e0c3830e41c30e0c3903830e790827030e0c39c0c3830e780c3830e7030e0c39e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
