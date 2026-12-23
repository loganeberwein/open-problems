import Book.Certs.D0
import Book.Certs.D1
import Book.Certs.D2
import Book.Certs.D3
import Book.Certs.D4
import Book.Certs.D5
import Book.Certs.D6
import Book.Certs.D7
import Book.Certs.D8
import Book.Certs.D9
import Book.Certs.D10
import Book.Certs.D11
import Book.Certs.D12
import Book.Certs.D13
import Book.Certs.D14
import Book.Certs.D15
import Book.Certs.D16
import Book.Certs.D17
import Book.Certs.D18
import Book.Certs.D19
import Book.Certs.D20
import Book.Certs.D21
import Book.Certs.D22
import Book.Certs.D23
import Book.Certs.D24
import Book.Certs.D25
import Book.Certs.D26
import Book.Certs.D27

namespace Book

theorem refuted_all : ∀ D, D ≤ 27 → Refuted D
  | 0, _ => refuted0
  | 1, _ => refuted1
  | 2, _ => refuted2
  | 3, _ => refuted3
  | 4, _ => refuted4
  | 5, _ => refuted5
  | 6, _ => refuted6
  | 7, _ => refuted7
  | 8, _ => refuted8
  | 9, _ => refuted9
  | 10, _ => refuted10
  | 11, _ => refuted11
  | 12, _ => refuted12
  | 13, _ => refuted13
  | 14, _ => refuted14
  | 15, _ => refuted15
  | 16, _ => refuted16
  | 17, _ => refuted17
  | 18, _ => refuted18
  | 19, _ => refuted19
  | 20, _ => refuted20
  | 21, _ => refuted21
  | 22, _ => refuted22
  | 23, _ => refuted23
  | 24, _ => refuted24
  | 25, _ => refuted25
  | 26, _ => refuted26
  | 27, _ => refuted27
  | n + 28, h => absurd h (by omega)

end Book
