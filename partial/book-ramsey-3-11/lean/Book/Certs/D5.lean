import Book.Check

namespace Book
def cert5 : String := include_bytes "../../certs/d5.lrat"
theorem refuted5 : Refuted 5 := checkCert_sound (cert := cert5) (by native_decide)
end Book
