import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3913 : run (boxR T) 60 229376 2031616 32768 65536 294912 299008 0x1070380e430e0c39e01c10380e790380e430e0c39c320c390780e10c3830e70c3830e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3914 : run (boxR T) 60 163840 2031616 32768 65536 299008 303104 0xc907041e0c83241c1079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3915 : run (boxR T) 60 229376 2031616 32768 65536 299008 303104 0x10c380e70c3830e4320c9e040e039c30e0390c3830e790c3830e40c9c107830e0c390c830e703241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
