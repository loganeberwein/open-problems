import Book.Check

namespace Book
def cert18 : String := include_bytes "../../certs/d18.lrat"
theorem refuted18 : Refuted 18 := checkCert_sound (cert := cert18) (by native_decide)
end Book
