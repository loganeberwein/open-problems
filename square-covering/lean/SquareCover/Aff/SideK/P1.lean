import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p3 : run (boxS T false false) 60 917504 262144 131072 262144 16384 24576 0x2090304e7082404c139e08430e021c0879c210c38087021e793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4 : run (boxS T false false) 60 786432 786432 262144 262144 16384 24576 0xc38270382430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5 : run (boxS T false false) 60 262144 524288 262144 524288 24576 32768 0x90272082421c902409c821082727201324c8320c0279324cb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
