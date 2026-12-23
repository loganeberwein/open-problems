import Book.Check

namespace Book
def cert9 : String := include_bytes "../../certs/d9.lrat"
theorem refuted9 : Refuted 9 := checkCert_sound (cert := cert9) (by native_decide)
end Book
