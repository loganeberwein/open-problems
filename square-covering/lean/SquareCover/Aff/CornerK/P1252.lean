import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3346 : run (boxR T) 60 851968 327680 65536 65536 253952 262144 0x320c39032704e04c3830e4320c39c0c939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3347 : run (boxR T) 60 851968 458752 65536 65536 253952 262144 0x41e00790c10783041e7041c810704e404c9e0380e43041e0c079c2107041e041c20907904c810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3348 : run (boxR T) 60 983040 393216 65536 131072 253952 262144 0x301e0c3901c0e0390c3830e783080e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
