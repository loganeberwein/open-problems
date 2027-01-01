import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4872 : run (boxR T) 60 1441792 1703936 131072 131072 368640 376832 0xe0c107903830e7041c09027820902703830e40e0c139e41302409e02409c0e0c390380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4873 : run (boxR T) 60 1441792 1966080 131072 131072 368640 376832 0xe0c10790c383041e7041c090278090270830e40e0c39e410702409e02409c0e0c3903830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
