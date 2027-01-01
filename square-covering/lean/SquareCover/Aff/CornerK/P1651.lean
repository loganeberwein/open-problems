import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4372 : run (boxR T) 60 131072 1179648 131072 131072 327680 335872 0x1070421e024209c093908241c13821070e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4373 : run (boxR T) 60 131072 1441792 131072 131072 327680 335872 0x10704e041c10790c082783024209e70409c20908278108270824209e42090270824e0824209c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
