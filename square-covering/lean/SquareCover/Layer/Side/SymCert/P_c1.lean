import SquareCover.Layer.Side.Sym

namespace SquareCover.Layer.Side.SymCert

set_option maxRecDepth 100000 in
theorem c1 : pC 3 4 = true := by decide +kernel

end SquareCover.Layer.Side.SymCert
