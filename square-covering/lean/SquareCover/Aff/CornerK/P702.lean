import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1875 : run (boxR T) 60 1114112 65536 65536 65536 65536 69632 0x41c3830e70320c39e030e0c39c0c3830e79082701c380c830e701e430e04c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1876 : run (boxR T) 60 1114112 65536 65536 65536 69632 73728 0x70e0320c39c07902701c078301e43084e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1877 : run (boxR T) 60 1114112 196608 65536 65536 65536 73728 0x30e04c39070c3830e421e0c8421c107807021e421c30e01c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
