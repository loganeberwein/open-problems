import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5256 : run (boxR T) 60 458752 131072 65536 131072 417792 425984 0x2090c3830e703830e4320c9e040e09c20390c380e790c83241c107830e0c390327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5257 : run (boxR T) 60 327680 393216 65536 131072 417792 425984 0x20908270380e430e1e08242039c0e0c902790840e039c30e0c390c832780390c380e70c3830e430e04c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
