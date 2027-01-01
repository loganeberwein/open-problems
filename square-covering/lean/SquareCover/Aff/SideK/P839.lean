import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2422 : run (boxR T) 60 1966080 1179648 131072 131072 131072 139264 0xc393902700c393830e0c3930c38030e70430e04c39e409e42009079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2423 : run (boxR T) 60 1966080 1441792 131072 131072 131072 139264 0xc3830209e700241e4080e7030e0c9e00e0c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2424 : run (boxR T) 60 1835008 1835008 262144 262144 131072 139264 0x30400279e0c0e0090279002409e7b0201c9c0301e7800279080241e7084e0c39004e409c870c10c38780e404e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
