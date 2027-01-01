import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4507 : run (boxR T) 60 2031616 1966080 65536 131072 335872 344064 0x107041e04209c2039080e7902430e0c39c090c38301e7830e0c3908270c38304e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4508 : run (boxR T) 60 131072 262144 131072 262144 344064 352256 0x30e0c390c3830e70c8324209e0c3830e40e0c39c20c90c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4509 : run (boxR T) 60 393216 131072 131072 131072 344064 352256 0x30e0c139082704c1381304e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
