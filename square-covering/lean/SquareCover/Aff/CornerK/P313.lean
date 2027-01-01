import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p857 : run (boxS T true false) 60 5087232 3342336 73728 65536 0 4096 0x103830e703830e430e0c39e0c3830e4301e0c10830e79c301e01c108327904c3820c39027024e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p858 : run (boxS T true false) 60 5234688 3211264 73728 65536 0 4096 0x1080e70830e430e0c39e0c3830e430e0c080e79c301e0c080e79041c1382039027024e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p859 : run (boxS T true false) 60 5234688 3342336 73728 65536 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
