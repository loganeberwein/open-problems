import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1915 : run (boxR T) 60 327680 1245184 65536 65536 65536 73728 0x209380209e70421c81072409320824209c9e01c1072041c139084209c810827279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1916 : run (boxR T) 60 425984 1114112 32768 65536 65536 69632 0x30e02409c820908272413208243209c9c9003241c9327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1917 : run (boxR T) 60 491520 1081344 32768 32768 65536 69632 0x107083241e04c024e020390279080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
