import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3061 : run (boxR T) 60 65536 917504 65536 131072 212992 221184 0x21087041e0c390840e0c9087084e084c39c10c3832780c383270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3062 : run (boxR T) 60 196608 851968 65536 65536 212992 221184 0x30e0c027908304e7009c0878087243024e00e4c20939e009c8324130824e084c139c210c84c2138130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3063 : run (boxR T) 60 196608 983040 65536 65536 212992 221184 0x20908270824209e0832420c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
