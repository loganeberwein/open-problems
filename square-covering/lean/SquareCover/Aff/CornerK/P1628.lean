import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4314 : run (boxR T) 60 2031616 1245184 65536 65536 319488 327680 0x3041e039041c107830e70c830e4070e0c39e08421c0e090c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4315 : run (boxR T) 60 1966080 1441792 131072 131072 319488 327680 0x103870824209e041c10790382430e09c20908327810708421e7041c1382090827041e410270e08242039c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4316 : run (boxR T) 60 1703936 1703936 131072 131072 319488 327680 0x130e04c1390830e70c381304e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
