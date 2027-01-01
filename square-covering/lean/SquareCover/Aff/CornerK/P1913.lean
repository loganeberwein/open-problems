import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5057 : run (boxR T) 60 393216 917504 131072 131072 393216 401408 0x8701e041c10790c3830e40e0c39c3210c3830e78320c90c3830e702430e0c9e70c380701e410c87041e04209c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5058 : run (boxR T) 60 589824 131072 65536 131072 393216 401408 0x320901c383270421e0421c07904c3832430e09c32090c82782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
