import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4945 : run (boxR T) 60 1507328 1245184 65536 65536 376832 385024 0x20390c3830e70830e4209e0382407041e0c1079c30e01c10790c3810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4946 : run (boxR T) 60 1376256 1376256 65536 65536 376832 385024 0x203908270c832409e03830e430e0c39c30e0c390c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4947 : run (boxR T) 60 1376256 1507328 65536 65536 376832 385024 0x10082782708021e432039070e0c0c939e0209c101c0e1380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
