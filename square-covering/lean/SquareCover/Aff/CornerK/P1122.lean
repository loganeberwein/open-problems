import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3005 : run (boxR T) 60 458752 1245184 65536 65536 196608 200704 0x32090c38324c0383278100e70321e7040870e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3006 : run (boxR T) 60 458752 1245184 65536 65536 200704 204800 0x70e01c390c3803930824039e70c8409038130e7030e0c9e030e0c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3007 : run (boxR T) 60 393216 1441792 131072 131072 196608 204800 0x10270421e01c07908240e0c39c32090c878210c82704e70c82430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
