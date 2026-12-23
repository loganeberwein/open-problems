import Book.Check

namespace Book
def cert13 : String := include_bytes "../../certs/d13.lrat"
theorem refuted13 : Refuted 13 := checkCert_sound (cert := cert13) (by native_decide)
end Book
