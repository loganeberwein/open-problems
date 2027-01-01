import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5302 : run (boxR T) 60 131072 1441792 131072 131072 417792 425984 0x107041e04c39041c1087830e7041c3830e41070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5303 : run (boxR T) 60 393216 1179648 131072 131072 417792 425984 0x107041e041c10790841c1078107041e7041c10781302409e4107041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5304 : run (boxR T) 60 393216 1441792 131072 131072 417792 425984 0x70e041c0279041c1078107041e70c3813041e4070e02409c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
