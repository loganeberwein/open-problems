import Book.Check

namespace Book
def cert10 : String := include_bytes "../../certs/d10.lrat"
theorem refuted10 : Refuted 10 := checkCert_sound (cert := cert10) (by native_decide)
end Book
