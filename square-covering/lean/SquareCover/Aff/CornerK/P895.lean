import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2394 : run (boxR T) 60 1900544 917504 65536 131072 114688 122880 0x1070e0c9041c38327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2395 : run (boxR T) 60 2031616 851968 65536 65536 114688 122880 0x10708421e0824209c39041c213820908270e70c84321e0c0c9032780e4303240c9e039c02409c9009027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2396 : run (boxR T) 60 2031616 983040 65536 65536 114688 122880 0x1070e0824209c39041c087820908270e70c84321e0c09027824302409e039c02409c9009027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
