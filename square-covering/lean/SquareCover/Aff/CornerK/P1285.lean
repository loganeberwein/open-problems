import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3442 : run (boxR T) 60 589824 851968 65536 65536 262144 266240 0x320c908270c84e0c3830e4320c9c13904c38130e70c3830e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3443 : run (boxR T) 60 589824 851968 65536 65536 266240 270336 0x209080e70c83241e08240e039c320c90790824c3832130e70c3830e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3444 : run (boxR T) 60 557056 983040 32768 65536 262144 266240 0x20390380e70824e0380e430e0c9c21390c8324c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
