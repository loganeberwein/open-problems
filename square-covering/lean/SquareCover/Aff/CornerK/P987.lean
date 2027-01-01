import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2644 : run (boxR T) 60 393216 1835008 131072 262144 139264 147456 0x1070380e430e01c10279e0830e40700e09e0c08279c0272082420c39c3908243209c078320908270e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2645 : run (boxR T) 60 655360 1310720 131072 262144 139264 147456 0x130e0c390c38270c382421e04070e0c9c10c380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
