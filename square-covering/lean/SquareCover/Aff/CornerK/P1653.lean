import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4376 : run (boxR T) 60 131072 1703936 131072 131072 327680 335872 0x2090827082409e0824209c20908279041c10780907041e708241c107820902708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4377 : run (boxR T) 60 65536 1966080 65536 131072 327680 335872 0x2090c83270824209e0c3830e420c9c209082790824209c2090827820c3908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
