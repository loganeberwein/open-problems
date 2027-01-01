import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4053 : run (boxR T) 60 360448 1900544 32768 65536 307200 311296 0xe10c3830e70c3830e4320c9e040e039c30e0390c3830e790c830e40c9c107830e0c390c832703241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4054 : run (boxR T) 60 327680 2031616 65536 65536 303104 307200 0x30e0390c1078301e701c10380e7807041e410c380e70c3830e4320c9e040e039c30e0390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
