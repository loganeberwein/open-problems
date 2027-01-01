import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2586 : run (boxR T) 60 1769472 1114112 65536 65536 131072 139264 0xe041c090279010781070824209e702409c107830e409027041e041c39e08421c38324210870e0c39c3210c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2587 : run (boxR T) 60 1769472 1245184 65536 65536 131072 135168 0x20c903084e70c84130e0c39e08430e01c39c0c38327908421c383270430e0c39c0c382780c8701e432030e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
