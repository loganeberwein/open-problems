import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4226 : run (boxR T) 60 458752 983040 65536 65536 319488 327680 0x2090c3830e70c3830e430e0c39e082430e0c39c30e0c390c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4227 : run (boxR T) 60 655360 131072 131072 131072 319488 327680 0x930824e08241c209082790c3830e708241c10782107041e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4228 : run (boxR T) 60 589824 393216 65536 131072 319488 327680 0x30e0c390c3830e70c3830e4209e0c3830e430e0c39c30e0c39082790824209c209078209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
