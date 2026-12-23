import Book.Check

namespace Book
def cert15 : String := include_bytes "../../certs/d15.lrat"
theorem refuted15 : Refuted 15 := checkCert_sound (cert := cert15) (by native_decide)
end Book
