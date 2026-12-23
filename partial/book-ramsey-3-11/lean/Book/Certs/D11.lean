import Book.Check

namespace Book
def cert11 : String := include_bytes "../../certs/d11.lrat"
theorem refuted11 : Refuted 11 := checkCert_sound (cert := cert11) (by native_decide)
end Book
