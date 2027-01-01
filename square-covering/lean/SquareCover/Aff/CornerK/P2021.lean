import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5337 : run (boxR T) 60 589824 131072 65536 131072 425984 434176 0x10827082430e0c39e0209c2090380e790c07830e4130e041c139c320c390c382780e0390c3830e70c3830e40c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5338 : run (boxR T) 60 720896 131072 65536 131072 425984 434176 0x701e0409c07901c8324107084209e04c08279c0e03904209c1087807041e7830e090c08783270c382401e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
