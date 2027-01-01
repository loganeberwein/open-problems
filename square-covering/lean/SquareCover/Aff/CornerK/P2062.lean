import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5441 : run (boxR T) 60 1376256 655360 65536 131072 434176 442368 0x20c3903830e708420c39e0c3807241301e041c1079c0c38072790824209c0e0390827820139082704c078107041e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5442 : run (boxR T) 60 1507328 655360 65536 131072 434176 442368 0x20908270380e4209e0804e4209c1301e041c10790804e79041c209078209070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
