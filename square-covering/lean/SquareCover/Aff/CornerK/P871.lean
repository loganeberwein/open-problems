import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2325 : run (boxR T) 60 393216 1703936 131072 131072 106496 114688 0x20c390870824209c3209027808270824209e4209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2326 : run (boxR T) 60 327680 1966080 65536 131072 106496 114688 0x1302090878041e4041e01079e0c041e013901380e79024c304e0c390c83278030e70c3830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2327 : run (boxR T) 60 458752 1966080 65536 131072 106496 114688 0x70e090324c0938030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
