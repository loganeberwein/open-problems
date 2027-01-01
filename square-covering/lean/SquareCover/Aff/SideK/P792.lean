import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2291 : run (boxR T) 60 1900544 917504 65536 131072 106496 114688 0x2041c39032704e0c2138304e409c1320380e4c04c902790830e7903241c8302409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2292 : run (boxR T) 60 2031616 917504 65536 131072 106496 114688 0x1301380e41e0824c30e0c390790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2293 : run (boxR T) 60 262144 1310720 262144 262144 106496 114688 0x2108270824209e0824209c3b04c138301ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
