import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2889 : run (boxR T) 60 1441792 1310720 131072 262144 172032 180224 0x30e0c0790c38024e70c380701e4093080e4e0830e41c301e01c079079e080e40701e0209c083279c0e0c3901c3802701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2890 : run (boxR T) 60 1310720 1835008 262144 262144 172032 180224 0x1070421e0421c2090827b08242039c0e04c09079038304e7820c90830e703830e42039ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
