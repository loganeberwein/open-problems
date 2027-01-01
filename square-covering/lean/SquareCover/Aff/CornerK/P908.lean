import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2433 : run (boxR T) 60 2064384 1245184 32768 65536 114688 118784 0xe10321c07830e4030e4e0c384c2139c30e10c38324c21381300c9e78009c03878070e7008701e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2434 : run (boxR T) 60 1998848 1245184 32768 65536 118784 122880 0x321084c1380327021e4c0701e01c39078070e0c390093821304e70c3841304e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
