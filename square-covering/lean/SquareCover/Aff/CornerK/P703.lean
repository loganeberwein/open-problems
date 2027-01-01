import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1878 : run (boxR T) 60 1245184 65536 65536 65536 65536 69632 0xc3830e7030e0c39e030e0c39c0c3830e7907030e0c39c0c3830e780c3830e7030e0c39e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1879 : run (boxR T) 60 1245184 65536 65536 65536 69632 73728 0x30e0c3903830e7030e0c39e030e0c39c0c3830e79070430e0c39c0c830e780c3830e704130e0c139e41321e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
