import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p295 : run (boxS T true false) 60 9142272 786432 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c10780c3900e7030e40c39e4107041e041c0390279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p296 : run (boxS T true false) 60 4866048 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p297 : run (boxS T true false) 60 5160960 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
