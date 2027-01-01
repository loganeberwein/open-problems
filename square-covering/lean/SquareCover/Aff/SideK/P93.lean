import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p289 : run (boxS T true false) 60 7815168 393216 147456 131072 20480 24576 0x30039e00380e7900e039304c093830824e4e708407009e01c39c30e039078101c38070e70380e4e40c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p290 : run (boxS T true false) 60 8110080 262144 147456 262144 16384 24576 0x209030e70c830e40c139e0430e0c39c0e0390c3807030e0c030e79e793 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
