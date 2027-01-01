import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5266 : run (boxR T) 60 589824 131072 65536 131072 417792 425984 0x9082708240e09e0824209c209079082430e0c39c30e0c390c830e780380e70380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5267 : run (boxR T) 60 720896 131072 65536 131072 417792 425984 0x10870409e041c107902407209c209082782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5268 : run (boxR T) 60 655360 393216 131072 131072 417792 425984 0x30e0c3901c380701e70c3830e43009e0c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
