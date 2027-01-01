import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5029 : run (boxR T) 60 983040 1769472 65536 65536 385024 393216 0x90270830e420c39e0c383041e40e0c139c3041e02409c10790c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5030 : run (boxR T) 60 851968 1900544 65536 65536 385024 393216 0x3041e041c10790c138107041e70241c10781070e410704e04c39e08421c10781070e42108704e04c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
