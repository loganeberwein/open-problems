import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4838 : run (boxR T) 60 917504 1703936 131072 131072 368640 376832 0x32090c82708241e0384209c20c908279082421c107820907041e70c382090701e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4839 : run (boxR T) 60 851968 1966080 65536 131072 368640 376832 0x10387007801e430e04c39e041c10c1380e790c3830e420c9c320c90780e0390c3830e70c3830e40c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
