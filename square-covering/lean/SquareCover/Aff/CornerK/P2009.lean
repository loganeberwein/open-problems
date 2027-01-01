import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5305 : run (boxR T) 60 131072 1703936 131072 131072 417792 425984 0x20902708421e0841c1390241c10781070e7041c107830e4107041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5306 : run (boxR T) 60 131072 1966080 131072 131072 417792 425984 0xe0c3903830e70c38243209e0c8243209c1079080e4209c32090c8278321087041e70841c107830e4107041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
