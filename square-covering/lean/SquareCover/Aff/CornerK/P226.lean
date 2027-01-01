import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p606 : run (boxS T true false) 60 6488064 1572864 589824 524288 40960 49152 0x203908270c3830e40e0c39e0430209e0c08279c0e03904c81327b0c3830e430e0c39c30e0c390c83278320c90704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p607 : run (boxS T true false) 60 7667712 1572864 589824 524288 40960 49152 0x9027041e0241c107b041c10781087041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p608 : run (boxS T true false) 60 8552448 1572864 294912 524288 40960 49152 0x30e0c390c3830e70832420c9e0c3830e430e0c39c20c908327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
