import Book.Check

namespace Book
def cert14 : String := include_bytes "../../certs/d14.lrat"
theorem refuted14 : Refuted 14 := checkCert_sound (cert := cert14) (by native_decide)
end Book
