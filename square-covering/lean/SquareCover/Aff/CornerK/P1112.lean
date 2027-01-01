import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2981 : run (boxR T) 60 327680 655360 65536 131072 196608 204800 0x209070824e0824c209390409c078090c382702430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2982 : run (boxR T) 60 458752 655360 65536 131072 196608 204800 0x30e0c3903830e70c824321e0c8421c209079082420c39c32102780c3901c381304e7032430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2983 : run (boxR T) 60 327680 917504 65536 131072 196608 204800 0x1070e0c3904130e0c39c0c8780c870e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
