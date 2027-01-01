import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4253 : run (boxR T) 60 1769472 196608 65536 65536 319488 327680 0x20c9041c07810701e702407209e0c830e402701e0209c39c209083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4254 : run (boxR T) 60 1703936 393216 131072 131072 319488 327680 0x70e041c07904209c1078209083270409e70c3830e4070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4255 : run (boxR T) 60 1900544 65536 65536 65536 319488 327680 0x30e0c390c3830e70c3830e420c39e041c138107041e430e04c139c130e041c10790c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
