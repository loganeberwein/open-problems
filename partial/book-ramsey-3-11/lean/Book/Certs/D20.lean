import Book.Check

namespace Book
def cert20 : String := include_bytes "../../certs/d20.lrat"
theorem refuted20 : Refuted 20 := checkCert_sound (cert := cert20) (by native_decide)
end Book
