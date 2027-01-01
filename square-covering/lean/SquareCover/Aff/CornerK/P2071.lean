import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5463 : run (boxR T) 60 327680 1179648 65536 131072 434176 442368 0x10c870824209e041c10790c3830e40e039c210c8327830e0c90c3830e704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5464 : run (boxR T) 60 458752 1179648 65536 131072 434176 442368 0x1070e01c390380e70c82430e0c39e0c38324130e01c39c2090c38327904c0e03907803930c3830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
