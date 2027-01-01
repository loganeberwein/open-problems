import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2590 : run (boxR T) 60 1572864 524288 524288 524288 262144 270336 0x20b082e032c3b082c20b8303830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2591 : run (boxR T) 60 262144 1572864 262144 524288 262144 270336 0x7b01c10781082704ee040e039c2090c3832782090827082409ec210720824c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2592 : run (boxR T) 60 786432 1572864 262144 524288 262144 270336 0xe0c3b0c832e0c3830ec30e0409c10827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2593 : run (boxR T) 60 1572864 1572864 524288 524288 262144 270336 0x230e0c3b02c0b83082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
