import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p314 : run (boxS T true false) 60 6340608 262144 147456 262144 0 8192 0x30e040c39c1030e790c3841304e0c39c30e104c13830e7830e0c3901c078030e700c39e70c3830e40701e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p315 : run (boxS T true false) 60 6193152 786432 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
