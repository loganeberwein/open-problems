import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p330 : run (boxS T true false) 60 8110080 131072 147456 131072 4096 8192 0x38270430e039e0209c10382790c138304e4c13802704e0209c3930e70824c382093241304e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p331 : run (boxS T true false) 60 8036352 393216 73728 131072 0 4096 0x3040e039e030e40c39c0c390c38301e790380e420c39c20c39087830e0c0790c38130e70c38130e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
