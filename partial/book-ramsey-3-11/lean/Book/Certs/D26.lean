import Book.Check

namespace Book
def cert26 : String := include_bytes "../../certs/d26.lrat"
theorem refuted26 : Refuted 26 := checkCert_sound (cert := cert26) (by native_decide)
end Book
