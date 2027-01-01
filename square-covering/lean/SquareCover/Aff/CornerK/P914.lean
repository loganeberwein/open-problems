import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2446 : run (boxR T) 60 2031616 2031616 65536 65536 114688 118784 0x2702409e0390c0902780c393024e7009c02780902724202409c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2447 : run (boxR T) 60 2031616 2031616 65536 65536 118784 122880 0x10704e0c38421c30e139041c38210872704c13830e0930c3824e421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2448 : run (boxR T) 60 262144 262144 262144 262144 122880 131072 0x3210c3830e70430e0c39e041c1087b082430e0c39c10c830e7820908270824ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
