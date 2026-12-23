import Book.Check

namespace Book
def cert12 : String := include_bytes "../../certs/d12.lrat"
theorem refuted12 : Refuted 12 := checkCert_sound (cert := cert12) (by native_decide)
end Book
