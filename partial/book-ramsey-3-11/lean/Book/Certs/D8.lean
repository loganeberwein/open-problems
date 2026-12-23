import Book.Check

namespace Book
def cert8 : String := include_bytes "../../certs/d8.lrat"
theorem refuted8 : Refuted 8 := checkCert_sound (cert := cert8) (by native_decide)
end Book
