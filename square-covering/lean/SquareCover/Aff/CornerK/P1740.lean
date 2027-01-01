import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4604 : run (boxR T) 60 327680 655360 65536 131072 352256 360448 0x2090827041e0824209c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4605 : run (boxR T) 60 458752 655360 65536 131072 352256 360448 0x30e0c390c3830e70c3830e420c9e0c3830e430e0c39c30e0c390c832790c8324209c2090827830e0c39083270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
