import SquareCover.Lines.K6789Tab
namespace SquareCover.Lines.K6789
set_option maxRecDepth 1000000
theorem p4 : run3 T false false 60 0 1048576 1048576 2097152 0 16384 0x30e0c390c078301e70c3830e41070e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5 : run3 T false false 60 0 1048576 1048576 2097152 16384 32768 0x30e0c3901c1078301e70c830e432041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p6 : run3 T false false 60 0 1048576 1048576 2097152 32768 49152 0x70e0c07904209c0781070409e703240c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p7 : run3 T false false 60 0 1048576 1048576 2097152 49152 65536 0x32041c39041c80908270e72 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K6789
