import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5460 : run (boxR T) 60 65536 1507328 65536 65536 438272 442368 0x1070e041c1079041c38107041e70830e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5461 : run (boxR T) 60 196608 1376256 65536 65536 434176 442368 0x30e0390380e70c107830e43041e0c39e0824209c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5462 : run (boxR T) 60 196608 1507328 65536 65536 434176 442368 0x30e0390c380e70c107830e43041e0c39e0824209c30e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
