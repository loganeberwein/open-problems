import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3669 : run (boxR T) 60 327680 1376256 65536 65536 282624 286720 0x30e0c390c20908278070824209e7024209c2090827820908270824e420930e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3670 : run (boxR T) 60 327680 1507328 65536 65536 278528 282624 0x90701e08241c390c3830e70c3830e430824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3671 : run (boxR T) 60 327680 1507328 65536 65536 282624 286720 0x1304e041c1390c3830e70c3830e430209e0c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
