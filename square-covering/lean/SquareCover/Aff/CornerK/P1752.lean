import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4636 : run (boxR T) 60 1703936 917504 131072 131072 352256 360448 0x30e0c10790c383041e7041c20908278209080e703830e40e0c39e4107082409e0824209c0e0c3903830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4637 : run (boxR T) 60 1966080 655360 131072 131072 352256 360448 0x107041e01c390c8072430e0c39c104c078327810c3830e704321e701c3830e4107041e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4638 : run (boxR T) 60 1966080 917504 131072 131072 352256 360448 0x30e0c90c3830e70c80e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
