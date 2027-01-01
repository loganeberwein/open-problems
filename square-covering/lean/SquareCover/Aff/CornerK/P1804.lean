import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4772 : run (boxR T) 60 1507328 1441792 65536 131072 360448 368640 0x70409e04209c20390830e790c3830e430e04c1079c320390409c10827810701e7830e090c380e70c380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4773 : run (boxR T) 60 1114112 1703936 65536 131072 360448 368640 0x21087041e01c079084209c21009c38038701e78108270240209e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
