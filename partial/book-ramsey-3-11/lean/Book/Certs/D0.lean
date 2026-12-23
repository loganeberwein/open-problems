import Book.Check

namespace Book
def cert0 : String := include_bytes "../../certs/d0.lrat"
theorem refuted0 : Refuted 0 := checkCert_sound (cert := cert0) (by native_decide)
end Book
