import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p564 : run (boxS T true false) 60 6635520 1835008 147456 262144 8192 16384 0x270824209e042039c20390c3830e79082420c9c209082780e0c390c3830e70c3830e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p565 : run (boxS T true false) 60 6930432 1835008 147456 262144 8192 16384 0x30e041c1079009c09082781070840e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
