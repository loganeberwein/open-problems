import SquareCover.Lines.K5Tab
namespace SquareCover.Lines.K5
set_option maxRecDepth 1000000
theorem p4 : run3 T false false 60 0 1048576 1048576 2097152 0 16384 0x301e0c3901c108278070421e7041c381070409e42090827041e0824209c209080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5 : run3 T false false 60 0 1048576 1048576 2097152 16384 32768 0x7041e0c07904209c20908278107084209e70c81070e41072024209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p6 : run3 T false false 60 0 1048576 1048576 2097152 32768 49152 0x108701e01c1027908240e09c1032782108270824209e7032401c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p7 : run3 T false false 60 0 1048576 1048576 2097152 49152 65536 0x10720409c390324320c9c82090c830e701e72 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K5
