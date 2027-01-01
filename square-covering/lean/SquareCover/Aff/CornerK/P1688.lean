import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4468 : run (boxR T) 60 65536 1966080 65536 131072 335872 344064 0x907041e0824209c1082790409c1027820c3908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4469 : run (boxR T) 60 196608 1966080 65536 131072 335872 344064 0x20902702409e0824209c20908279082420c39c090827820c3908270830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4470 : run (boxR T) 60 327680 1703936 65536 131072 335872 344064 0x30e0c3908270c3824209e0824209c209082790841c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
