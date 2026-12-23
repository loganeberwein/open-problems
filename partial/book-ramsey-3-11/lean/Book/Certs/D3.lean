import Book.Check

namespace Book
def cert3 : String := include_bytes "../../certs/d3.lrat"
theorem refuted3 : Refuted 3 := checkCert_sound (cert := cert3) (by native_decide)
end Book
