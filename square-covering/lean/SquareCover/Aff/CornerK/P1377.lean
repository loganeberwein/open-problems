import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3681 : run (boxR T) 60 65536 1900544 65536 65536 278528 282624 0x30e0c390c027830209e70c2090827808270824209e4209082708241e0824209c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3682 : run (boxR T) 60 65536 1900544 65536 65536 282624 286720 0x30e0c390c3830e70c108278304209e4108270824209e0824209c20390879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3683 : run (boxR T) 60 65536 2031616 65536 65536 278528 282624 0x209082708241e0824209c209027908241c38209070e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
