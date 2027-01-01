import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4107 : run (boxR T) 60 851968 327680 65536 65536 311296 319488 0x30e0c390c1380704e704c38130e430e0c39e0c078301e4070e01c39c130e04c390c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4108 : run (boxR T) 60 851968 458752 65536 65536 311296 319488 0xe0c390c3830e70c078301e407041e01c1079e0c3830e430e0c39c301e0c07901c1380704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
