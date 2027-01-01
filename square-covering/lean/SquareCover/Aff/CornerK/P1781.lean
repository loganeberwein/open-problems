import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4715 : run (boxR T) 60 1245184 655360 65536 131072 360448 368640 0x30e0c390c383270c3824209e0c383243209c20908790c383243209c20908782090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4716 : run (boxR T) 60 1114112 917504 65536 131072 360448 368640 0x32090c82708421e082421c10790824209c10782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4717 : run (boxR T) 60 1245184 851968 65536 65536 360448 368640 0x1070e0c390c3830e70c3832430e0c9e0c3830e430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
