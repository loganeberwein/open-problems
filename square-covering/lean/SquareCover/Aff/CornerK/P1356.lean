import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3628 : run (boxR T) 60 851968 393216 65536 131072 278528 286720 0xe0390c3830e70c3830e43209e08240e039c30e0c9082790c8324209c209078320c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3629 : run (boxR T) 60 983040 393216 65536 131072 278528 286720 0x902704209e0824209c090827904209c0e0390380e78108708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3630 : run (boxR T) 60 589824 655360 65536 131072 278528 286720 0x209087041e08241c10790841c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
