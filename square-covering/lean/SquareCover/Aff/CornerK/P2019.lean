import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5332 : run (boxR T) 60 196608 655360 65536 131072 425984 434176 0x3041e041c039079040e039c0e0390c3830e78103830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5333 : run (boxR T) 60 65536 851968 65536 65536 425984 434176 0x30e0c390c13830e70c1383240701e01c39e0c380e430e0c9c210c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5334 : run (boxR T) 60 65536 983040 65536 65536 425984 434176 0xe03903830e70c107830e43041e0c39e08240e09c2108279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
