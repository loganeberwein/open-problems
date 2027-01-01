import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2774 : run (boxR T) 60 655360 1179648 131072 131072 155648 163840 0x30e1070c3841e04c1390c8324c100e78100e704209e70c3841c210827813021e40c8270824209e01c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2775 : run (boxR T) 60 655360 1441792 131072 131072 155648 163840 0x20c39009c02780c390c387032430e1e7030e402701e02430e1c090c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
