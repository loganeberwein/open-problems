import Book.Check

namespace Book
def cert21 : String := include_bytes "../../certs/d21.lrat"
theorem refuted21 : Refuted 21 := checkCert_sound (cert := cert21) (by native_decide)
end Book
