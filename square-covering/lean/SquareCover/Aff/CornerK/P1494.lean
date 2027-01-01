import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3973 : run (boxR T) 60 851968 131072 65536 131072 303104 311296 0x30e0c3908270c824209e0824209c20908790c1382093041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3974 : run (boxR T) 60 983040 131072 65536 131072 303104 311296 0xe03908270c3830e4209e0380e42039c30e0c3908279024c38209304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3975 : run (boxR T) 60 851968 327680 65536 65536 303104 311296 0x301e0c0790c3830e70c3830e4320c9e0c07830e430e0c39c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
