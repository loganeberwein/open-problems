import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2785 : run (boxR T) 60 1245184 1245184 65536 65536 159744 163840 0x30024e41e0024e4c093084e084c39390387021382130e41c130e0c39078301e01c3930c3830e4039e421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2786 : run (boxR T) 60 1114112 1441792 65536 131072 155648 163840 0x30e01c0790420c39c10830e7820c390c38270830e430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
