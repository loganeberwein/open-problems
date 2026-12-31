import SquareCover.Lines.K5Tab
namespace SquareCover.Lines.K5
set_option maxRecDepth 1000000
theorem p8 : run3 T false false 60 1048576 2097152 0 1048576 0 16384 0x30e0c3904c138070409e701c1087807041e42090708241e0824209c2090830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p9 : run3 T false false 60 1048576 2097152 0 1048576 16384 32768 0x301e0c079081304e70421c2090827810704209e41304e024c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p10 : run3 T false false 60 1048576 2097152 0 1048576 32768 49152 0x130841e01c107902708241c0e0902782108270824209e40139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p11 : run3 T false false 60 1048576 2097152 0 1048576 49152 65536 0x1304e04c2093930824c20938209070380e41e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K5
