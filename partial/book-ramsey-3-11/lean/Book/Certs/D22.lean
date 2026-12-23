import Book.Check

namespace Book
def cert22 : String := include_bytes "../../certs/d22.lrat"
theorem refuted22 : Refuted 22 := checkCert_sound (cert := cert22) (by native_decide)
end Book
