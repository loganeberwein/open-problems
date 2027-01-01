import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3554 : run (boxR T) 60 2031616 65536 65536 65536 274432 278528 0xc383270e01c390824c209027820930824209e70c3830e4321082702039e0209c038279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3555 : run (boxR T) 60 2031616 196608 65536 65536 270336 278528 0x210c3832704209e04209c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3556 : run (boxR T) 60 1966080 393216 131072 131072 270336 278528 0x70e0c3901c38070e70c382430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
