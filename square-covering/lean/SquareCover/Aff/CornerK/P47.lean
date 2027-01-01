import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p133 : run (boxS T true false) 60 3686400 786432 147456 262144 32768 40960 0x380e70c380e4320c9e00e039c0e090c832790841c381070e4c38130e0c390c83270324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p134 : run (boxS T true false) 60 3981312 786432 147456 262144 32768 40960 0x104c03209e008279380c38700827840e130824e00c9c2090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p135 : run (boxS T true false) 60 4423680 524288 294912 524288 32768 40960 0x104c1380c387030e1e7041304e030e1c0c3879e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
