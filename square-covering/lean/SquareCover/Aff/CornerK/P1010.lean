import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2702 : run (boxR T) 60 1376256 917504 65536 131072 147456 155648 0x3210c87041e041c390c8410c0390782090704e70130e0c39e030e0c39c0c879c1030e0c9c078781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2703 : run (boxR T) 60 1507328 851968 65536 65536 147456 151552 0xe041c39084039c0c13813009e7810c3807021e7002701e01c9e70c8240841c380701e7030e1e00721c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
