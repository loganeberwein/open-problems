import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4495 : run (boxR T) 60 1703936 1441792 131072 131072 335872 344064 0x20c9087041e082421c1390c8243209c10878107041e7041c07830e4107041e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4496 : run (boxR T) 60 1966080 1179648 131072 131072 335872 344064 0x30e0c090790c38302409e70241c2039080e7820908270824209e4107080e42039e0824209c2108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
