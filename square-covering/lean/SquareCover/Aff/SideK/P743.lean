import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2147 : run (boxR T) 60 1900544 917504 65536 131072 81920 90112 0x870421e01c0790c3830e41c30e0c39027832100e70c38240e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2148 : run (boxR T) 60 2031616 917504 65536 131072 81920 90112 0xc3827021e0c07900e4c20c393830e0c39070c383241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2149 : run (boxR T) 60 131072 1310720 131072 262144 81920 90112 0x1081304e704204c139e0c3830e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
