import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1865 : run (boxR T) 60 983040 393216 65536 131072 65536 73728 0x41e039010782701072404c9e038240e09c1070241e0c1079041c8041e790824209c13820908270c8041e420139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1866 : run (boxR T) 60 589824 589824 65536 65536 65536 73728 0x1e10c2107830e70c80701e4209070e041c39e0430e0c39c07041e010790421c108278304209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
