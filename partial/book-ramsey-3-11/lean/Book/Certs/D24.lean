import Book.Check

namespace Book
def cert24 : String := include_bytes "../../certs/d24.lrat"
theorem refuted24 : Refuted 24 := checkCert_sound (cert := cert24) (by native_decide)
end Book
