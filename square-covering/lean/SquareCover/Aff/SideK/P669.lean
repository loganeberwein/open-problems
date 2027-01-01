import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1927 : run (boxR T) 60 131072 393216 131072 131072 65536 73728 0x13041e041c1079030e7041c0824209e02090827903804e781070209082780824209e40824e0209079e408241e0c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1928 : run (boxR T) 60 393216 131072 131072 131072 65536 73728 0xc3830e70320c9e030e0c39c0c383279041c1078039070c3830e41e701c380701e40e08324c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
