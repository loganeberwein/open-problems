import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1143 : run (boxS T true true) 60 2949120 3538944 589824 1179648 8192 16384 0x10c3830e704320c39e041c107b040c39c1030e78107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1144 : run (boxS T true true) 60 4128768 2949120 589824 589824 8192 16384 0x10703804e4209e041c2090827b041c10781072430e041c9c10782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
