import Book.Check

namespace Book
def cert16 : String := include_bytes "../../certs/d16.lrat"
theorem refuted16 : Refuted 16 := checkCert_sound (cert := cert16) (by native_decide)
end Book
