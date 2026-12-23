import Book.Check

namespace Book
def cert2 : String := include_bytes "../../certs/d2.lrat"
theorem refuted2 : Refuted 2 := checkCert_sound (cert := cert2) (by native_decide)
end Book
