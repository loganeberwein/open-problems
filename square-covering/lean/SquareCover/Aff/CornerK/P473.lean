import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1263 : run (boxS T true true) 60 3981312 8994816 147456 147456 0 8192 0x1072041c1079041c8107041e7041e02409c810724090272041c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1264 : run (boxS T true true) 60 3981312 9289728 147456 147456 0 8192 0x1072041c1079041c8107041e7041e02409c810724090272041c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1265 : run (boxS T true true) 60 4202496 8404992 73728 147456 0 4096 0x824209e041c0e02409c90380902727904c203907830e04c1390704c13820c3902704e420241c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
