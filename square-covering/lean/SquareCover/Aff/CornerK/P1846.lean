import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4878 : run (boxR T) 60 2031616 1179648 65536 131072 368640 376832 0x20c90c380701e7082430e01c079e0c3830e430e09c30e0c390c3827904c13830e43209c130e0c3908278209070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4879 : run (boxR T) 60 1966080 1441792 131072 131072 368640 376832 0x30e01c07901c078090830e702420c39e70c830e40701e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
