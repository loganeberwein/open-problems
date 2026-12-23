import Book.Check

namespace Book
def cert17 : String := include_bytes "../../certs/d17.lrat"
theorem refuted17 : Refuted 17 := checkCert_sound (cert := cert17) (by native_decide)
end Book
