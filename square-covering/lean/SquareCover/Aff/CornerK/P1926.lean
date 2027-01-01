import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5093 : run (boxR T) 60 1900544 983040 65536 65536 393216 401408 0x90270241e082430e0c39c20903279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5094 : run (boxR T) 60 2031616 851968 65536 65536 393216 397312 0x301e0c139024209c0902781080e7082420c39e7041c1078108270409e40907041e08240c9c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5095 : run (boxR T) 60 2031616 851968 65536 65536 397312 401408 0x30e0c390c810704e70c13813041e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5096 : run (boxR T) 60 2031616 983040 65536 65536 393216 401408 0x3210c3830e7082407201c9e04301e0c9c10c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
