import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1904 : run (boxR T) 60 1966080 131072 131072 131072 65536 73728 0x30e0c3900e7030e0c39e030e0c39c0c3830e790827030e0c39c0c3830e780c3830e7030e0c39e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1905 : run (boxR T) 60 1966080 393216 131072 131072 65536 73728 0x7210c3830e4c30e0c393830e0c3930c3830e4e70430e0c3930c3830e4e0c3832430e0c39c30e10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
