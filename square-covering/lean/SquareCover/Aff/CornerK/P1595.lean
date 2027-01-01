import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4232 : run (boxR T) 60 851968 327680 65536 65536 319488 327680 0x30e0c390380e7041c1381070e40e0c39e0c078301e4304e0c139c1070e04c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4233 : run (boxR T) 60 851968 458752 65536 65536 319488 327680 0xe0390c3830e70c3830e43041e0c1079e0380e430e0c39c30e0c0790c10783041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4234 : run (boxR T) 60 983040 393216 65536 131072 319488 327680 0x10708240e039e0409c20903827904c2039027809070c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
