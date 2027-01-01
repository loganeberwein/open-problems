import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2608 : run (boxR T) 60 524288 1572864 524288 524288 294912 303104 0x20b0801ee0c380ec301e0c3bb01380704ec320209c1087b830209e04209c2090827b0824209c213830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2609 : run (boxR T) 60 1572864 1572864 524288 524288 294912 303104 0xb080ee0c3830ec30e0c3bb0c3830ec20b830e0c3b0c3832ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
