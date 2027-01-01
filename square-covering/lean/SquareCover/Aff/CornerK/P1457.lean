import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3884 : run (boxR T) 60 2031616 65536 65536 65536 299008 303104 0x13041e04c10790c3830e7041c30e0c390780e039070c3830e41e4304e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3885 : run (boxR T) 60 2031616 196608 65536 65536 294912 299008 0x70e01c390c3830e40e0c39c10c3830e78320c90c3830e70430e0c39e70c3830e410c3832701e0321c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3886 : run (boxR T) 60 1998848 196608 32768 65536 299008 303104 0x70e0c390c8430e0c39c10c38327810c3830e704321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
