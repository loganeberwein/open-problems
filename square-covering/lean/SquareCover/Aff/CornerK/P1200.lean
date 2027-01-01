import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3213 : run (boxR T) 60 720896 327680 65536 65536 237568 245760 0x32090270e0843209c39009327041e01c3830e43210270e041c39c0879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3214 : run (boxR T) 60 720896 458752 65536 65536 237568 245760 0xe039084209c38070e70c830e40c9e040e039c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
