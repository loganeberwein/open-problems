import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4209 : run (boxR T) 60 1900544 1769472 65536 65536 311296 315392 0x10270380e430e0c39e01c2090c827908241c093830e0c390270c8324e70c3824209c107821070e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4210 : run (boxR T) 60 1900544 1769472 65536 65536 315392 319488 0x30e024c0902790c38130e7024c138320c39027024e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4211 : run (boxR T) 60 2031616 1638400 65536 65536 311296 319488 0x209070832421e0830e42039c30e0c1390279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
