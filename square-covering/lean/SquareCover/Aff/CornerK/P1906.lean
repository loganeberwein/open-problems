import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5038 : run (boxR T) 60 1441792 1179648 131072 131072 385024 393216 0x10701e082409c09079041c10780902702409e70c138107041e4107041e0409c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5039 : run (boxR T) 60 1376256 1441792 65536 131072 385024 393216 0x209032708241e0c0780e4213024e0c0e139c20c90c80c930e790241c078209070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5040 : run (boxR T) 60 1507328 1441792 65536 131072 385024 393216 0x3032039e0c139041c10780827024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
