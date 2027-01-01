import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2356 : run (boxR T) 60 2031616 1114112 65536 65536 106496 110592 0x10c3830e7030e0c9e021c0790380c39303830e4e7030e1c0c87807240393030e4e0c38324c30e0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2357 : run (boxR T) 60 1998848 1114112 32768 65536 110592 114688 0x701e0c3930c3830e404c139e0c8430e0c39c210c3830e790c107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2358 : run (boxR T) 60 2064384 1114112 32768 65536 110592 114688 0x1304e0c3930c38070e4e0c38324039c30e1030e790827 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
