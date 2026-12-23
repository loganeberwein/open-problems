import Book.Check

namespace Book
def cert23 : String := include_bytes "../../certs/d23.lrat"
theorem refuted23 : Refuted 23 := checkCert_sound (cert := cert23) (by native_decide)
end Book
