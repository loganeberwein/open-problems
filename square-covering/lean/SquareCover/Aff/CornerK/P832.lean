import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2218 : run (boxR T) 60 1441792 1835008 131072 262144 90112 98304 0x2041c90810727024209e08090272430e1070c38409e032430e0c9c39c070e090c38409c30e102783030e1e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2219 : run (boxR T) 60 1703936 1310720 131072 262144 90112 98304 0xe024c0939038270c10780930824e43041e039e0382430e0c39c3041e0c390c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
