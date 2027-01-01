import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3434 : run (boxR T) 60 917504 131072 131072 131072 262144 270336 0x2039082708241e0380e42039c20c939041c0780930e704c107830e430409e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3435 : run (boxR T) 60 851968 393216 65536 131072 262144 270336 0x30e0c390c3830e70c832409e0c10783041e430e0c139c3204c90790c83241c1078320c90704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
