import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2391 : run (boxR T) 60 1998848 720896 32768 65536 118784 122880 0x321024c209382130c84e4c2093084e01c07900e780701e009c07903830e701c078430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2392 : run (boxR T) 60 2064384 688128 32768 32768 118784 122880 0xe0c03939304c0e0c9380e0c3930830e4e4e080e4039c30e0c39087830e10701e40c9c30e107041e01c07900e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2393 : run (boxR T) 60 2064384 753664 32768 32768 118784 122880 0x10c0780727008721e0824209c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
