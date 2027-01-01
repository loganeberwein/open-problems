import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4737 : run (boxR T) 60 327680 1441792 65536 131072 360448 368640 0x107041e02420c39c108279082430e09c090827830e09070c8241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4738 : run (boxR T) 60 458752 1441792 65536 131072 360448 368640 0x10270409e082430e0c39c090830e790c830e430e09c20c390c3827830e090870c382421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4739 : run (boxR T) 60 131072 1835008 131072 262144 360448 368640 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e041c079c30e0c390c38070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
