import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3573 : run (boxR T) 60 458752 1376256 65536 65536 270336 274432 0x21e0901c1078041e708241c2093821082708241e4130e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3574 : run (boxR T) 60 458752 1376256 65536 65536 274432 278528 0x8241e0079041c138107041e708241c3820907024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3575 : run (boxR T) 60 458752 1507328 65536 65536 270336 278528 0x2090380e70c210c82783021e42108270824209e0209c20908279e0824209c30e0390c2090827830209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
