import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2528 : run (boxR T) 60 1900544 2031616 65536 65536 122880 126976 0x30e01c07904209c102781304e70c380701e410270409e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2529 : run (boxR T) 60 1900544 2031616 65536 65536 126976 131072 0x10702409e02409c39041c0902780902701e70c3832430e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2530 : run (boxR T) 60 2031616 1900544 65536 65536 122880 126976 0x30e0c107903804e7041c0902781070e410702409e0421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
