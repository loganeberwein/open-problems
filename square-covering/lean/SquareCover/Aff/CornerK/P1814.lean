import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4795 : run (boxR T) 60 655360 262144 131072 262144 368640 376832 0x30e04c0790c38304e70c1381070824e4130e0c39e0c8324209c32090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4796 : run (boxR T) 60 917504 262144 131072 262144 368640 376832 0x30e0c390c383270c3830e42039e0c3832430e0c39c30e0c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
