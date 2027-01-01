import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2426 : run (boxR T) 60 1769472 1114112 65536 65536 114688 122880 0xc3930c38324e0c38324c213930c84c13810327021e4e040c39c0c3832780c82701e41c08701e0c3900c93084e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2427 : run (boxR T) 60 1769472 1245184 65536 65536 114688 122880 0x21c0783270e1 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2428 : run (boxR T) 60 1703936 1441792 131072 131072 114688 122880 0xe090870841e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
