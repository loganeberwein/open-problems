import SquareCover.Lines.K6789Tab
namespace SquareCover.Lines.K6789
set_option maxRecDepth 1000000
theorem p12 : run3 T false false 60 1048576 2097152 1048576 2097152 0 16384 0x2090380e70380e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p13 : run3 T false false 60 1048576 2097152 1048576 2097152 16384 32768 0xe090c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p14 : run3 T false false 60 1048576 2097152 1048576 2097152 32768 49152 0x30e0c390c3830e70c3830e407041e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p15 : run3 T false false 60 1048576 2097152 1048576 2097152 49152 65536 0x30e0c39041c10878301e701c1078301e42108270824209e0421c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K6789
