import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4802 : run (boxR T) 60 1441792 393216 131072 131072 368640 376832 0x30e0c3900e0c39c0c8780c383270e70c383041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4803 : run (boxR T) 60 1114112 655360 65536 131072 368640 376832 0x30e0c390c383270824209e0c824209c10790824209c210782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4804 : run (boxR T) 60 1245184 655360 65536 131072 368640 376832 0x9070830e420c39e03830e40e0c39c30e0c390c383279041c203902780e0c39080e70c824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
