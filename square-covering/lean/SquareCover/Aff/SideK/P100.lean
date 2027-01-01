import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p308 : run (boxS T true false) 60 7225344 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p309 : run (boxS T true false) 60 7520256 262144 147456 262144 24576 32768 0x324c139301304e4e0c8324c138321030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p310 : run (boxS T true false) 60 7225344 786432 147456 262144 24576 32768 0x380e70824321e00e039c13904c813240701e1c01c0787830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
