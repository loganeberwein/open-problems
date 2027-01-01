import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1801 : run (boxS T true true) 60 7962624 8847360 294912 589824 24576 32768 0x902700780801e4201079e402409e020107908041e79e02409c024039e001e010790107807279013808241e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1802 : run (boxS T true true) 60 8847360 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1803 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 32768 40960 0x30e0c8107041ec2041c107bb0c38201c07b08070eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
