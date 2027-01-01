import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1283 : run (boxS T true true) 60 2949120 5898240 589824 1179648 8192 16384 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1284 : run (boxS T true true) 60 3833856 5308416 294912 589824 8192 16384 0x41e0824209c210879010278209082708421e7041e0090278209082708421e40902702409e0824209c2139c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
