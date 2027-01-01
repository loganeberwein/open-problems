import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3923 : run (boxR T) 60 458752 1769472 65536 65536 299008 303104 0xe0390c07830e7041c10c380e7807040e09e40e0390c830e70c3830e40c9e040e039c30e0c390c830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3924 : run (boxR T) 60 294912 1900544 32768 65536 294912 299008 0x10380e70c3830e4320c39e041c0e0390c3830e790c3830e4320c9c0c907830e0390c3830e70c83241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
