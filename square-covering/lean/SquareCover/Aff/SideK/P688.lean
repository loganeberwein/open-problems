import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1984 : run (boxR T) 60 327680 1114112 65536 65536 65536 73728 0x2039082703241e0c210784200939c209070e0824209c908093279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1985 : run (boxR T) 60 327680 1245184 65536 65536 65536 73728 0x9380209e7041c81072413204209c9e01072041c390421c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1986 : run (boxR T) 60 425984 1114112 32768 65536 65536 69632 0x30e041c80907241320421c9c90024c9327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
