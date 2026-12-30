import SquareCover.Layer.Side.Sym

namespace SquareCover.Layer.Side.SymCert

set_option maxRecDepth 100000 in
theorem s1 : stripSym 1 = true := by decide +kernel

end SquareCover.Layer.Side.SymCert
