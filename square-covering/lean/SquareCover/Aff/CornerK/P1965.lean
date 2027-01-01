import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5192 : run (boxR T) 60 458752 131072 65536 131072 409600 417792 0x1087038240e0c39e0242039c2090c38327903824320c39c320c39080e780e0c390c38301e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5193 : run (boxR T) 60 327680 393216 65536 131072 409600 417792 0x20c390c38070e70c8324209e03830e430e09c0903827901c107813240e09c30e090c8278210708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
