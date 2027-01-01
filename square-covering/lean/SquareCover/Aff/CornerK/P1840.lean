import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4864 : run (boxR T) 60 1245184 1638400 65536 65536 368640 372736 0x1302409e0241c210790c1078107041e708421c10781070e421087041e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4865 : run (boxR T) 60 1245184 1638400 65536 65536 372736 376832 0xe0c3903830e70c10781070824209e43041e0409c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4866 : run (boxR T) 60 1245184 1769472 65536 65536 368640 372736 0x3041e0409c10790c107809027041e708421c107830e421087041e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
