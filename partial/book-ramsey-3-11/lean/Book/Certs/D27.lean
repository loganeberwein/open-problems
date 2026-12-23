import Book.Check

namespace Book
def cert27 : String := include_bytes "../../certs/d27.lrat"
theorem refuted27 : Refuted 27 := checkCert_sound (cert := cert27) (by native_decide)
end Book
