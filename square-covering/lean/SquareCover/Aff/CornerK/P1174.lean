import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3145 : run (boxR T) 60 1835008 1572864 262144 524288 221184 229376 0x2090827084209e0824209c0e10827b0824209c0780902704209ee0c13830ec1304e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3146 : run (boxR T) 60 65536 65536 65536 65536 229376 237568 0x20c90832700e41e0241c38070409e41070e0c090279c1304e01c07908130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3147 : run (boxR T) 60 65536 196608 65536 65536 229376 237568 0x2090c3830e7082430e0c39e0c80e4070e0c079c09083279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
