import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2504 : run (boxR T) 60 1769472 1245184 65536 65536 122880 126976 0xc840c39c10c3830e7810c383270321e700c82701e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2505 : run (boxR T) 60 1769472 1245184 65536 65536 126976 131072 0xc3827021e01c9030e4c30e0c393830e0c3930c3824e701c8430e0c93084e040c39c0c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2506 : run (boxR T) 60 1703936 1441792 131072 131072 122880 131072 0x21087041e0c3908421c107830e70c8243209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
