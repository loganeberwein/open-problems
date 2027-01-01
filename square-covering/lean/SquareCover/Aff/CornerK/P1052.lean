import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2813 : run (boxR T) 60 1114112 851968 65536 65536 163840 167936 0x1009c3832432039c10830e780c3830e7030e0c39e700830e7030e0c9e030e1c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2814 : run (boxR T) 60 1114112 851968 65536 65536 167936 172032 0x827209024c20c139380e0c07930c3830e4209e70c84301e01c3903270c3832409e0c84209c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2815 : run (boxR T) 60 1114112 983040 65536 65536 163840 172032 0x20908270c84321e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
