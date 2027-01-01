import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3541 : run (boxR T) 60 851968 589824 65536 65536 270336 278528 0xe0c3903270380e430e0c39e0c3830e4320c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3542 : run (boxR T) 60 851968 720896 65536 65536 270336 278528 0x210380e70c3830e4320c9e040e1c30e00790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3543 : run (boxR T) 60 983040 655360 65536 131072 270336 278528 0x90827041e041c210879082409c20908278107084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
