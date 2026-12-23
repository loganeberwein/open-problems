import Book.Check

namespace Book
def cert19 : String := include_bytes "../../certs/d19.lrat"
theorem refuted19 : Refuted 19 := checkCert_sound (cert := cert19) (by native_decide)
end Book
