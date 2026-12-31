import SquareCover.Lines.K6789Tab
namespace SquareCover.Lines.K6789
set_option maxRecDepth 1000000
theorem p8 : run3 T false false 60 1048576 2097152 0 1048576 0 16384 0x30e0c390c3830e70c078301e41304e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p9 : run3 T false false 60 1048576 2097152 0 1048576 16384 32768 0x30e0c390804e701c1087807041e404e04c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p10 : run3 T false false 60 1048576 2097152 0 1048576 32768 49152 0x304e0c07902704c2090781070409e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p11 : run3 T false false 60 1048576 2097152 0 1048576 49152 65536 0x4e04c139304c1380930824e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K6789
