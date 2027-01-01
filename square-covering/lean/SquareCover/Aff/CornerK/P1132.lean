import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3030 : run (boxR T) 60 917504 131072 131072 131072 204800 212992 0x10380e708421c20938107084e410720c9e00e09c3041e0c390c832790c3830e43209c380e0908270e704c38130e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3031 : run (boxR T) 60 851968 327680 65536 65536 204800 212992 0x720420c39c0939083241c383209327024321e080e4209c20c9382090870824e42093204c9c30e1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
