import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3279 : run (boxR T) 60 851968 458752 65536 65536 245760 249856 0x4209e008790c20938210270c824e70824c82132430380e420c9e0c0380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3280 : run (boxR T) 60 851968 458752 65536 65536 249856 253952 0xe00902790c38304e70824c0e10827820c9300e1e410704e009c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3281 : run (boxR T) 60 983040 393216 65536 131072 245760 253952 0x93024e00c9c02790c0e0390380e78130380e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
