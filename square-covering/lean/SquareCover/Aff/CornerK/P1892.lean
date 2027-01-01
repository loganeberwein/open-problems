import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5002 : run (boxR T) 60 1638400 917504 65536 131072 385024 393216 0x102702409e082420c39c20c90832790830e430e09c209082782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5003 : run (boxR T) 60 1769472 851968 65536 65536 385024 393216 0x30e01c3904c3830e70c830e430e09e0c382421c32090879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5004 : run (boxR T) 60 1769472 983040 65536 65536 385024 393216 0x20c3908327024209e0c380701e410270e02421c139c3201c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
