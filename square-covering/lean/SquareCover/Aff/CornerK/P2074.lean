import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5471 : run (boxR T) 60 196608 1769472 65536 65536 434176 442368 0x30e0390c380e70c107830e43041e0c39e0824209c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5472 : run (boxR T) 60 65536 1900544 65536 65536 434176 442368 0x30e041c1079041c38107041e70832420c39e0c107830e43041e0c39c1070e041c1079041c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
