import Book.Check

namespace Book
def cert6 : String := include_bytes "../../certs/d6.lrat"
theorem refuted6 : Refuted 6 := checkCert_sound (cert := cert6) (by native_decide)
end Book
