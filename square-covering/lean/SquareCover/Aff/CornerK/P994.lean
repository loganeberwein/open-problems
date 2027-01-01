import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2660 : run (boxR T) 60 1507328 1703936 65536 131072 139264 147456 0x3210c827041e0420c39c1030e790c824027009e09c09009c027827830e090870c383241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2661 : run (boxR T) 60 1441792 1966080 131072 131072 139264 147456 0x320901c3832704321e041c3904c38324321c21078321087041e70c82430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
