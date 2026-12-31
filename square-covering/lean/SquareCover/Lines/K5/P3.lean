import SquareCover.Lines.K5Tab
namespace SquareCover.Lines.K5
set_option maxRecDepth 1000000
theorem p12 : run3 T false false 60 1048576 2097152 1048576 2097152 0 16384 0x2090c3830e70c380e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p13 : run3 T false false 60 1048576 2097152 1048576 2097152 16384 32768 0xe090c3830e70c3830e4301e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p14 : run3 T false false 60 1048576 2097152 1048576 2097152 32768 49152 0x30e0390c07830e70c07830e41087084209e01c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p15 : run3 T false false 60 1048576 2097152 1048576 2097152 49152 65536 0x301e0c390421c2108278070421e70421c2108278070421e4209038270382430e0c39e084209c209038279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K5
