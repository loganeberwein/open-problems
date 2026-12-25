import CliqueFactors.Cert.Encode

/-! Certificates for class size 1. Letters: classes of `x₂ x₃ x₄` (B big, V second, C third). -/

namespace CliqueFactors.Cert.K1

lrat_unsat BBC.raw "certificates/r1_m4_BBC.cnf" "certificates/r1_m4_BBC.lrat"
cert_tags BBC 1 0 1 3 BBC.raw.cnf "certificates/r1_m4_BBC.tag"
theorem BBC.noCex.{u} : NoCex.{u} 1 0 1 3 := noCex_of _ _ BBC.ok BBC.raw

lrat_unsat BBV.raw "certificates/r1_m4_BBV.cnf" "certificates/r1_m4_BBV.lrat"
cert_tags BBV 1 0 1 2 BBV.raw.cnf "certificates/r1_m4_BBV.tag"
theorem BBV.noCex.{u} : NoCex.{u} 1 0 1 2 := noCex_of _ _ BBV.ok BBV.raw

lrat_unsat BVC.raw "certificates/r1_m4_BVC.cnf" "certificates/r1_m4_BVC.lrat"
cert_tags BVC 1 0 2 3 BVC.raw.cnf "certificates/r1_m4_BVC.tag"
theorem BVC.noCex.{u} : NoCex.{u} 1 0 2 3 := noCex_of _ _ BVC.ok BVC.raw

lrat_unsat CBB.raw "certificates/r1_m4_CBB.cnf" "certificates/r1_m4_CBB.lrat"
cert_tags CBB 1 3 0 1 CBB.raw.cnf "certificates/r1_m4_CBB.tag"
theorem CBB.noCex.{u} : NoCex.{u} 1 3 0 1 := noCex_of _ _ CBB.ok CBB.raw

lrat_unsat CBV.raw "certificates/r1_m4_CBV.cnf" "certificates/r1_m4_CBV.lrat"
cert_tags CBV 1 3 0 2 CBV.raw.cnf "certificates/r1_m4_CBV.tag"
theorem CBV.noCex.{u} : NoCex.{u} 1 3 0 2 := noCex_of _ _ CBV.ok CBV.raw

lrat_unsat VBB.raw "certificates/r1_m4_VBB.cnf" "certificates/r1_m4_VBB.lrat"
cert_tags VBB 1 2 0 1 VBB.raw.cnf "certificates/r1_m4_VBB.tag"
theorem VBB.noCex.{u} : NoCex.{u} 1 2 0 1 := noCex_of _ _ VBB.ok VBB.raw

lrat_unsat VBC.raw "certificates/r1_m4_VBC.cnf" "certificates/r1_m4_VBC.lrat"
cert_tags VBC 1 2 0 3 VBC.raw.cnf "certificates/r1_m4_VBC.tag"
theorem VBC.noCex.{u} : NoCex.{u} 1 2 0 3 := noCex_of _ _ VBC.ok VBC.raw

end CliqueFactors.Cert.K1
