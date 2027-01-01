import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4200 : run (boxR T) 60 1900544 1179648 65536 131072 311296 319488 0x210870c80e432039e01c2108790382430e09c070e039041c3830e78108270840e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4201 : run (boxR T) 60 2031616 1179648 65536 131072 311296 319488 0x7041e01c39082430e0c39c210c383278103870421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4202 : run (boxR T) 60 1966080 1441792 131072 131072 311296 319488 0x30e04c390c07830e7041c2090c82783041e4210870c82432039e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
