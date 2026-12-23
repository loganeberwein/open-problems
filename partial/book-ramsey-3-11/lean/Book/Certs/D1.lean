import Book.Check

namespace Book
def cert1 : String := include_bytes "../../certs/d1.lrat"
theorem refuted1 : Refuted 1 := checkCert_sound (cert := cert1) (by native_decide)
end Book
