import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2469 : run (boxR T) 60 1867776 720896 32768 65536 126976 131072 0x2100e41c320c393830e10701e702130e01c079e00701e0209c079c01c078790c039380e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2470 : run (boxR T) 60 1933312 720896 32768 65536 126976 131072 0xe0c3900e70c824304e024c0e0c390279e00e4300e4e0841c103879c103841c1078027009e790c090780902700e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
