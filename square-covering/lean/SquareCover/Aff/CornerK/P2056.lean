import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5429 : run (boxR T) 60 851968 131072 65536 131072 434176 442368 0x908270842039e08324320c39c103832790c830e420c39c30e0390c80e7830e0c390c380701e70c38070e4304e0c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5430 : run (boxR T) 60 983040 131072 65536 131072 434176 442368 0x3203908270432039e0380e4209c320c390380e790382409c30e0c390827830e0c390c380701e703832430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
