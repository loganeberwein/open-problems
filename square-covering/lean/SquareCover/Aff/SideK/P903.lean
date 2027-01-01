import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2622 : run (boxR T) 60 524288 524288 524288 524288 327680 335872 0x203b00780870824209ee0c107830ec2130e0c3bb0824209c209382132c20b830e0c3b0c02780704eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2623 : run (boxR T) 60 1572864 524288 524288 524288 327680 335872 0x10704e04c3b0c3832e041c0780704ec20824209c2107bb082c30e0b820209cb082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
