import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4177 : run (boxR T) 60 360448 2031616 32768 65536 311296 315392 0x7041e0c079040e039c30e0390c3830e78107038430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4178 : run (boxR T) 60 294912 2031616 32768 65536 315392 319488 0x30e0c390c8327041e0c380e430e0c39c320c9079041c10780c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4179 : run (boxR T) 60 360448 2031616 32768 65536 315392 319488 0x107038430e0c39e01c10380e790380e430e0c39c320c390278210c380e70c3830e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
