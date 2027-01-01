import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3080 : run (boxR T) 60 1835008 786432 262144 262144 212992 221184 0x30e01c107b0c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3081 : run (boxR T) 60 65536 1179648 65536 131072 212992 221184 0x1070e0c9009c83240e03930c824e038324c39c1009c38070e783209084c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3082 : run (boxR T) 60 196608 1114112 65536 65536 212992 221184 0x20c3908270c3800e7020c9e4209e0c0380e78093040e0c39e420c9c0c3832701e021c390084e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
