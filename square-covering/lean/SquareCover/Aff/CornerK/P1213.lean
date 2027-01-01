import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3248 : run (boxR T) 60 458752 1441792 65536 131072 237568 245760 0x7040e09e01c0382790824304e0c39c30e0c390c10878301e7810c380e70c380e40720c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3249 : run (boxR T) 60 65536 1703936 65536 131072 237568 245760 0xe0390c3830e70c8324e0380e4320c39c20902790c83241c38320c390327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
