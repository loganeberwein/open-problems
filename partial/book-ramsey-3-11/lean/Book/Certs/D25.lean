import Book.Check

namespace Book
def cert25 : String := include_bytes "../../certs/d25.lrat"
theorem refuted25 : Refuted 25 := checkCert_sound (cert := cert25) (by native_decide)
end Book
