import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p57 : run (boxS T true false) 60 2654208 524288 294912 524288 24576 32768 0x32090701e04c13830e4c1304e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p58 : run (boxS T true false) 60 3244032 524288 294912 524288 24576 32768 0x20908270e0824209c3900e039c210c3830e7808270209e70c3830e421320c9e0130e4c13830e009c3930e4c1304e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p59 : run (boxS T true false) 60 3686400 262144 147456 262144 24576 32768 0xc9300e4e0c8324c0e00279393 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
