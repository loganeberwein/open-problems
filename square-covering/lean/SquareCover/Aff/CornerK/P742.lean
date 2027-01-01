import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1976 : run (boxR T) 60 1114112 131072 65536 131072 73728 81920 0x21082704e0c3830e421c320c390827901c80701e4209c078301e0c3908701c8070e404c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1977 : run (boxR T) 60 1245184 65536 65536 65536 73728 81920 0x70e0324209c079070c3830e41e0c3830e40e039c0830e7830e0c390380e70430e0c39e4321c070e0320c39c079079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1978 : run (boxR T) 60 1245184 196608 65536 65536 73728 81920 0x107041e0c8421c0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
