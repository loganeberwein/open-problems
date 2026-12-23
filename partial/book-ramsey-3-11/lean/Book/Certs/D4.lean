import Book.Check

namespace Book
def cert4 : String := include_bytes "../../certs/d4.lrat"
theorem refuted4 : Refuted 4 := checkCert_sound (cert := cert4) (by native_decide)
end Book
