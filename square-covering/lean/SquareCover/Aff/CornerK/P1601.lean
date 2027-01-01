import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4248 : run (boxR T) 60 1441792 262144 131072 262144 319488 327680 0x32090c83270824209e0c38070e410c8701e041c079c320c90c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4249 : run (boxR T) 60 1179648 786432 131072 262144 319488 327680 0xe090c380e70c3830e430e0c39e0c3830e40e0c39c0e0390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4250 : run (boxR T) 60 1441792 786432 131072 262144 319488 327680 0x30e0c90c383270c8243209e0c3832430e09c30e0390830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
