import SquareCover.Layer.Side.Sym

namespace SquareCover.Layer.Side.SymCert

set_option maxRecDepth 100000 in
theorem b0 : pB 0 6 = true := by decide +kernel

end SquareCover.Layer.Side.SymCert
