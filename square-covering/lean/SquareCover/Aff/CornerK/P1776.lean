import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4702 : run (boxR T) 60 458752 655360 65536 131072 360448 368640 0x20903830e703830e430e0c9e0380e430e0c39c30e0c390c832790c3830e4320c9c2090878320c90c832708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4703 : run (boxR T) 60 327680 917504 65536 131072 360448 368640 0x10704209e04209c10827908242039c2090c832782090c3830e70383241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4704 : run (boxR T) 60 458752 917504 65536 131072 360448 368640 0x7041e01c10790409c090827809082708242039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
