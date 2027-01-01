import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2294 : run (boxR T) 60 262144 262144 262144 262144 106496 114688 0xc3830e70430e0c39e0c0e0c3907b043209c2090827830e0c3908270c3830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2295 : run (boxR T) 60 262144 786432 262144 262144 106496 114688 0x20901c38070e7030e1e03809304e41c130e0c393b01c0e03903801e7830e0c39070c10783041e430e04c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
