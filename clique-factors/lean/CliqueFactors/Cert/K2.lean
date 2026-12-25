import CliqueFactors.Cert.Encode

/-! Certificates for class size 2. Letters: classes of `x₂ x₃ x₄` (B big, V second, C third). -/

namespace CliqueFactors.Cert.K2

lrat_unsat BBB.raw "certificates/r2_m4_BBB.cnf" "certificates/r2_m4_BBB.lrat"
cert_tags BBB 2 0 1 2 BBB.raw.cnf "certificates/r2_m4_BBB.tag"
theorem BBB.noCex.{u} : NoCex.{u} 2 0 1 2 := noCex_of _ _ BBB.ok BBB.raw

lrat_unsat BBC.raw "certificates/r2_m4_BBC.cnf" "certificates/r2_m4_BBC.lrat"
cert_tags BBC 2 0 1 5 BBC.raw.cnf "certificates/r2_m4_BBC.tag"
theorem BBC.noCex.{u} : NoCex.{u} 2 0 1 5 := noCex_of _ _ BBC.ok BBC.raw

lrat_unsat BBV.raw "certificates/r2_m4_BBV.cnf" "certificates/r2_m4_BBV.lrat"
cert_tags BBV 2 0 1 3 BBV.raw.cnf "certificates/r2_m4_BBV.tag"
theorem BBV.noCex.{u} : NoCex.{u} 2 0 1 3 := noCex_of _ _ BBV.ok BBV.raw

lrat_unsat BCC.raw "certificates/r2_m4_BCC.cnf" "certificates/r2_m4_BCC.lrat"
cert_tags BCC 2 0 5 6 BCC.raw.cnf "certificates/r2_m4_BCC.tag"
theorem BCC.noCex.{u} : NoCex.{u} 2 0 5 6 := noCex_of _ _ BCC.ok BCC.raw

lrat_unsat BVC.raw "certificates/r2_m4_BVC.cnf" "certificates/r2_m4_BVC.lrat"
cert_tags BVC 2 0 3 5 BVC.raw.cnf "certificates/r2_m4_BVC.tag"
theorem BVC.noCex.{u} : NoCex.{u} 2 0 3 5 := noCex_of _ _ BVC.ok BVC.raw

lrat_unsat BVV.raw "certificates/r2_m4_BVV.cnf" "certificates/r2_m4_BVV.lrat"
cert_tags BVV 2 0 3 4 BVV.raw.cnf "certificates/r2_m4_BVV.tag"
theorem BVV.noCex.{u} : NoCex.{u} 2 0 3 4 := noCex_of _ _ BVV.ok BVV.raw

lrat_unsat CBB.raw "certificates/r2_m4_CBB.cnf" "certificates/r2_m4_CBB.lrat"
cert_tags CBB 2 5 0 1 CBB.raw.cnf "certificates/r2_m4_CBB.tag"
theorem CBB.noCex.{u} : NoCex.{u} 2 5 0 1 := noCex_of _ _ CBB.ok CBB.raw

lrat_unsat CBC.raw "certificates/r2_m4_CBC.cnf" "certificates/r2_m4_CBC.lrat"
cert_tags CBC 2 5 0 6 CBC.raw.cnf "certificates/r2_m4_CBC.tag"
theorem CBC.noCex.{u} : NoCex.{u} 2 5 0 6 := noCex_of _ _ CBC.ok CBC.raw

lrat_unsat CBV.raw "certificates/r2_m4_CBV.cnf" "certificates/r2_m4_CBV.lrat"
cert_tags CBV 2 5 0 3 CBV.raw.cnf "certificates/r2_m4_CBV.tag"
theorem CBV.noCex.{u} : NoCex.{u} 2 5 0 3 := noCex_of _ _ CBV.ok CBV.raw

lrat_unsat CVC.raw "certificates/r2_m4_CVC.cnf" "certificates/r2_m4_CVC.lrat"
cert_tags CVC 2 5 3 6 CVC.raw.cnf "certificates/r2_m4_CVC.tag"
theorem CVC.noCex.{u} : NoCex.{u} 2 5 3 6 := noCex_of _ _ CVC.ok CVC.raw

lrat_unsat CVV.raw "certificates/r2_m4_CVV.cnf" "certificates/r2_m4_CVV.lrat"
cert_tags CVV 2 5 3 4 CVV.raw.cnf "certificates/r2_m4_CVV.tag"
theorem CVV.noCex.{u} : NoCex.{u} 2 5 3 4 := noCex_of _ _ CVV.ok CVV.raw

lrat_unsat VBB.raw "certificates/r2_m4_VBB.cnf" "certificates/r2_m4_VBB.lrat"
cert_tags VBB 2 3 0 1 VBB.raw.cnf "certificates/r2_m4_VBB.tag"
theorem VBB.noCex.{u} : NoCex.{u} 2 3 0 1 := noCex_of _ _ VBB.ok VBB.raw

lrat_unsat VBC.raw "certificates/r2_m4_VBC.cnf" "certificates/r2_m4_VBC.lrat"
cert_tags VBC 2 3 0 5 VBC.raw.cnf "certificates/r2_m4_VBC.tag"
theorem VBC.noCex.{u} : NoCex.{u} 2 3 0 5 := noCex_of _ _ VBC.ok VBC.raw

lrat_unsat VBV.raw "certificates/r2_m4_VBV.cnf" "certificates/r2_m4_VBV.lrat"
cert_tags VBV 2 3 0 4 VBV.raw.cnf "certificates/r2_m4_VBV.tag"
theorem VBV.noCex.{u} : NoCex.{u} 2 3 0 4 := noCex_of _ _ VBV.ok VBV.raw

lrat_unsat VCC.raw "certificates/r2_m4_VCC.cnf" "certificates/r2_m4_VCC.lrat"
cert_tags VCC 2 3 5 6 VCC.raw.cnf "certificates/r2_m4_VCC.tag"
theorem VCC.noCex.{u} : NoCex.{u} 2 3 5 6 := noCex_of _ _ VCC.ok VCC.raw

lrat_unsat VVC.raw "certificates/r2_m4_VVC.cnf" "certificates/r2_m4_VVC.lrat"
cert_tags VVC 2 3 4 5 VVC.raw.cnf "certificates/r2_m4_VVC.tag"
theorem VVC.noCex.{u} : NoCex.{u} 2 3 4 5 := noCex_of _ _ VVC.ok VVC.raw

end CliqueFactors.Cert.K2
