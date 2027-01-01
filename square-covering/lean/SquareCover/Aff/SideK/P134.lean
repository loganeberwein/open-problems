import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p401 : run (boxS T true false) 60 6045696 2752512 147456 131072 16384 24576 0xc39030e703830e420c39e0c383041e430e0c139c30e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p402 : run (boxS T true false) 60 6045696 3014656 147456 131072 16384 24576 0xe0c39030e70c3830e430e0c39e0c38107041e430e041c1079c3041e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
