import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5013 : run (boxR T) 60 1998848 851968 32768 65536 389120 393216 0x8704209e0421c1038790c3830e4320c39c320c390780e108270c3824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5014 : run (boxR T) 60 2064384 851968 32768 65536 389120 393216 0x107041e024209c1082790241c2090c380e781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5015 : run (boxR T) 60 2031616 983040 65536 65536 385024 393216 0x2090c38070e7082430e0c39e0c38070e4102701e02421c1079c30e0c3901c078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
