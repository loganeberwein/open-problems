import Book.Check

namespace Book
def cert7 : String := include_bytes "../../certs/d7.lrat"
theorem refuted7 : Refuted 7 := checkCert_sound (cert := cert7) (by native_decide)
end Book
