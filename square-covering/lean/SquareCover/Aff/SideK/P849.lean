import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2456 : run (boxR T) 60 1441792 917504 131072 131072 147456 155648 0x1084039c0c38107021e780c07800e70e7030e0c9e70401c3830e7030e1e01c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2457 : run (boxR T) 60 1835008 524288 262144 524288 147456 155648 0x203930c38301e40e0c139e03b009c07824304e024c039079c104c2090780e1027020c39e78130ee03830ec20c0907bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
