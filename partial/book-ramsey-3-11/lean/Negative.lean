import Book.Certs
open Book
-- damaged certificates and mismatched formula/certificate pairs must be rejected
#eval checkCert 13 cert13
#eval checkCert 13 (cert13.take (cert13.length / 2)).toString
#eval checkCert 13 cert14
#eval checkCert 13 ""
