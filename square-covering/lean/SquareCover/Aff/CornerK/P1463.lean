import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3897 : run (boxR T) 60 327680 1179648 65536 131072 294912 303104 0xe0390c3830e70c3832409e03804e430e0c39c3204c9082790c83241c138320907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3898 : run (boxR T) 60 458752 1179648 65536 131072 294912 303104 0x107041e041c09080e7904209c2039082781080e70c3830e420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3899 : run (boxR T) 60 327680 1376256 65536 65536 294912 303104 0x2090270801e430e0c1079e080e4209c01e0c027901c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
