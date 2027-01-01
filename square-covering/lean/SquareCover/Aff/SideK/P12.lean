import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p43 : run (boxS T true false) 60 4055040 393216 73728 131072 16384 20480 0x10c0380e70c8243209e00e039c20908279380c38070039e7021082780209e430e0c3930824e0c3830e40c39c20939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p44 : run (boxS T true false) 60 3907584 393216 73728 131072 20480 24576 0xe03908241c381070e70c8324e0380e41070e01c39c320c903279013204c930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
