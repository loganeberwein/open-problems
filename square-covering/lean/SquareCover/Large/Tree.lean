import SquareCover.Large.Range
import SquareCover.Large.Data.F0
import SquareCover.Large.Data.F1
import SquareCover.Large.Data.F2
import SquareCover.Large.Data.F3
import SquareCover.Large.Data.F4
import SquareCover.Large.Data.F5
import SquareCover.Large.Data.F6
import SquareCover.Large.Data.F7
import SquareCover.Large.Data.F8
import SquareCover.Large.Data.F9
import SquareCover.Large.Data.F10
import SquareCover.Large.Data.F11
import SquareCover.Large.Data.F12
import SquareCover.Large.Data.F13
import SquareCover.Large.Data.F14
import SquareCover.Large.Data.F15
import SquareCover.Large.Data.F16
import SquareCover.Large.Data.F17
import SquareCover.Large.Data.F18
import SquareCover.Large.Data.F19
import SquareCover.Large.Data.F20
import SquareCover.Large.Data.F21
import SquareCover.Large.Data.F22
import SquareCover.Large.Data.F23
import SquareCover.Large.Data.F24
import SquareCover.Large.Data.F25
import SquareCover.Large.Data.F26
import SquareCover.Large.Data.F27
import SquareCover.Large.Data.F28
import SquareCover.Large.Data.F29
import SquareCover.Large.Data.F30
import SquareCover.Large.Data.F31
import SquareCover.Large.Data.F32
import SquareCover.Large.Data.F33
import SquareCover.Large.Data.F34
import SquareCover.Large.Data.F35
import SquareCover.Large.Data.F36
import SquareCover.Large.Data.F37
import SquareCover.Large.Data.F38
import SquareCover.Large.Data.F39
import SquareCover.Large.Data.F40
import SquareCover.Large.Data.F41
import SquareCover.Large.Data.F42
import SquareCover.Large.Data.F43
import SquareCover.Large.Data.F44
import SquareCover.Large.Data.F45
import SquareCover.Large.Data.F46
import SquareCover.Large.Data.F47
import SquareCover.Large.Data.F48
import SquareCover.Large.Data.F49
import SquareCover.Large.Data.F50
import SquareCover.Large.Data.F51
import SquareCover.Large.Data.F52
import SquareCover.Large.Data.F53
import SquareCover.Large.Data.F54
import SquareCover.Large.Data.F55
import SquareCover.Large.Data.F56
import SquareCover.Large.Data.F57
import SquareCover.Large.Data.F58
import SquareCover.Large.Data.F59
import SquareCover.Large.Data.F60
import SquareCover.Large.Data.F61
import SquareCover.Large.Data.F62
import SquareCover.Large.Data.F63
import SquareCover.Large.Data.F64
import SquareCover.Large.Data.F65
import SquareCover.Large.Data.F66
import SquareCover.Large.Data.F67
import SquareCover.Large.Data.F68
import SquareCover.Large.Data.F69
import SquareCover.Large.Data.F70
import SquareCover.Large.Data.F71
import SquareCover.Large.Data.F72
import SquareCover.Large.Data.F73
import SquareCover.Large.Data.F74
import SquareCover.Large.Data.F75
import SquareCover.Large.Data.F76
import SquareCover.Large.Data.F77
import SquareCover.Large.Data.F78
import SquareCover.Large.Data.F79
import SquareCover.Large.Data.F80
import SquareCover.Large.Data.F81
set_option maxRecDepth 100000
namespace SquareCover.Large

theorem g0 : Good false 334495744 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c0 (by decide) (by decide) (by decide) (by decide) (by decide)
def m0 := Range.of_good g0
theorem g1 : Good false 334495744 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1 := Range.of_good g1
theorem g2 : Good false 334495744 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2 := Range.of_good g2
theorem g3 : Good false 334495744 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c3 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3 := Range.of_good g3
theorem g4 : Good false 334495744 268435456 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c4 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g5 : Good false 334495744 805306368 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c5 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n4 : Good false 334495744 536870912 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g4 g5
def m5 := Range.of_good n4
theorem g6 : Good false 179568640 335544320 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c6 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g7 : Good false 179568640 469762048 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c7 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n6 : Good false 179568640 402653184 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g6 g7
theorem g8 : Good false 282853376 402653184 2281701376 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c8 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n7 : Good false 231211008 402653184 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n6 g8
theorem g9 : Good false 231211008 402653184 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c9 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n8 : Good false 231211008 402653184 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n7 g9
theorem g10 : Good false 231211008 134217728 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c10 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n9 : Good false 231211008 268435456 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g10 n8
theorem g11 : Good false 437780480 268435456 2415919104 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c11 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n10 : Good false 334495744 268435456 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n9 g11
theorem g12 : Good false 334495744 268435456 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c12 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n11 : Good false 334495744 268435456 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n10 g12
theorem g13 : Good false 179568640 603979776 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c13 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g14 : Good false 179568640 738197504 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c14 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n12 : Good false 179568640 671088640 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g13 g14
theorem g15 : Good false 282853376 671088640 2281701376 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c15 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n13 : Good false 231211008 671088640 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n12 g15
theorem g16 : Good false 231211008 671088640 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c16 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n14 : Good false 231211008 671088640 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n13 g16
theorem g17 : Good false 153747456 872415232 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c17 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g18 : Good false 205389824 872415232 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c18 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n15 : Good false 179568640 872415232 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g17 g18
theorem g19 : Good false 179568640 872415232 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c19 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n16 : Good false 179568640 872415232 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n15 g19
theorem g20 : Good false 153747456 973078528 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c20 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g21 : Good false 153747456 1040187392 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c21 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n17 : Good false 153747456 1006632960 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g20 g21
theorem g22 : Good false 205389824 1006632960 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c22 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n18 : Good false 179568640 1006632960 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n17 g22
theorem g23 : Good false 179568640 1006632960 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c23 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n19 : Good false 179568640 1006632960 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n18 g23
theorem n20 : Good false 179568640 939524096 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n16 n19
theorem g24 : Good false 282853376 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c24 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n21 : Good false 231211008 939524096 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n20 g24
theorem g25 : Good false 231211008 939524096 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c25 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n22 : Good false 231211008 939524096 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n21 g25
theorem n23 : Good false 231211008 805306368 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n14 n22
theorem g26 : Good false 437780480 671088640 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c26 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g27 : Good false 437780480 939524096 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c27 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n24 : Good false 437780480 805306368 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g26 g27
theorem n25 : Good false 334495744 805306368 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n23 n24
theorem g28 : Good false 334495744 805306368 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c28 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n26 : Good false 334495744 805306368 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n25 g28
theorem n27 : Good false 334495744 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n11 n26
def m28 := Range.of_good n27
theorem g29 : Good false 334495744 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c29 (by decide) (by decide) (by decide) (by decide) (by decide)
def m29 := Range.of_good g29
theorem g30 : Good false 334495744 536870912 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c30 (by decide) (by decide) (by decide) (by decide) (by decide)
def m30 := Range.of_good g30
theorem g31 : Good false 334495744 536870912 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c31 (by decide) (by decide) (by decide) (by decide) (by decide)
def m31 := Range.of_good g31
def m32 := Range.merge_y m0 m1
def m33 := Range.merge_y m32 m2
def m34 := Range.merge_y m33 m3
def m35 := Range.merge_y m34 m5
def m36 := Range.merge_y m35 m28
def m37 := Range.merge_y m36 m29
def m38 := Range.merge_y m37 m30
def m39 := Range.merge_y m38 m31
theorem g32 : Good false 334495744 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c32 (by decide) (by decide) (by decide) (by decide) (by decide)
def m40 := Range.of_good g32
theorem g33 : Good false 334495744 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c33 (by decide) (by decide) (by decide) (by decide) (by decide)
def m41 := Range.of_good g33
theorem g34 : Good false 334495744 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c34 (by decide) (by decide) (by decide) (by decide) (by decide)
def m42 := Range.of_good g34
theorem g35 : Good false 334495744 1610612736 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c35 (by decide) (by decide) (by decide) (by decide) (by decide)
def m43 := Range.of_good g35
theorem g36 : Good false 386138112 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c36 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g37 : Good false 489422848 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c37 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n44 : Good false 437780480 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g36 g37
theorem g38 : Good false 437780480 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c38 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n45 : Good false 437780480 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g38 n44
theorem g39 : Good false 437780480 1744830464 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c39 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n46 : Good false 437780480 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g39 n45
theorem g40 : Good false 231211008 1879048192 1342177280 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c40 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n47 : Good false 334495744 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g40 n46
theorem g41 : Good false 179568640 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c41 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g42 : Good false 282853376 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c42 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n48 : Good false 231211008 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g41 g42
theorem g43 : Good false 231211008 1744830464 1744830464 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c43 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n49 : Good false 231211008 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g43 n48
theorem g44 : Good false 153747456 2046820352 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c44 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g45 : Good false 153747456 2046820352 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c45 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n50 : Good false 153747456 2046820352 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g44 g45
theorem g46 : Good false 153747456 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c46 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n51 : Good false 153747456 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n50 g46
theorem g47 : Good false 205389824 2046820352 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c47 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g48 : Good false 205389824 2046820352 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c48 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n52 : Good false 205389824 2046820352 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g47 g48
theorem g49 : Good false 205389824 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c49 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n53 : Good false 205389824 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n52 g49
theorem n54 : Good false 179568640 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n51 n53
theorem g50 : Good false 179568640 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c50 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n55 : Good false 179568640 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g50 n54
theorem g51 : Good false 179568640 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c51 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n56 : Good false 179568640 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g51 n55
theorem g52 : Good false 269942784 1962934272 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c52 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g53 : Good false 269942784 1996488704 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c53 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n57 : Good false 269942784 1979711488 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g52 g53
theorem g54 : Good false 244121600 1979711488 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c54 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n58 : Good false 257032192 1979711488 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g54 n57
theorem g55 : Good false 257032192 1979711488 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c55 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n59 : Good false 257032192 1979711488 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g55 n58
theorem g56 : Good false 257032192 1912602624 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c56 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n60 : Good false 257032192 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g56 n59
theorem g57 : Good false 321585152 1895825408 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c57 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g58 : Good false 321585152 1929379840 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c58 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n61 : Good false 321585152 1912602624 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g57 g58
theorem g59 : Good false 295763968 1912602624 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c59 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n62 : Good false 308674560 1912602624 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g59 n61
theorem g60 : Good false 308674560 1912602624 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c60 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n63 : Good false 308674560 1912602624 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g60 n62
theorem g61 : Good false 295763968 1962934272 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c61 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g62 : Good false 295763968 1996488704 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c62 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n64 : Good false 295763968 1979711488 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g61 g62
theorem g63 : Good false 321585152 1962934272 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c63 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g64 : Good false 321585152 1996488704 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c64 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n65 : Good false 321585152 1979711488 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g63 g64
theorem n66 : Good false 308674560 1979711488 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n64 n65
theorem g65 : Good false 308674560 1979711488 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c65 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n67 : Good false 308674560 1979711488 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g65 n66
theorem n68 : Good false 308674560 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n63 n67
theorem n69 : Good false 282853376 1946157056 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n60 n68
theorem g66 : Good false 282853376 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c66 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n70 : Good false 282853376 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g66 n69
theorem g67 : Good false 244121600 2046820352 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c67 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g68 : Good false 269942784 2046820352 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c68 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n71 : Good false 257032192 2046820352 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g67 g68
theorem g69 : Good false 257032192 2046820352 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c69 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n72 : Good false 257032192 2046820352 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g69 n71
theorem g70 : Good false 257032192 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c70 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n73 : Good false 257032192 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n72 g70
theorem g71 : Good false 295763968 2046820352 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c71 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g72 : Good false 321585152 2046820352 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c72 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n74 : Good false 308674560 2046820352 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g71 g72
theorem g73 : Good false 308674560 2046820352 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c73 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n75 : Good false 308674560 2046820352 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g73 n74
theorem g74 : Good false 308674560 2113929216 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c74 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g75 : Good false 308674560 2113929216 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c75 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n76 : Good false 308674560 2113929216 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g74 g75
theorem n77 : Good false 308674560 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n75 n76
theorem n78 : Good false 282853376 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n73 n77
theorem g76 : Good false 282853376 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c76 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n79 : Good false 282853376 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g76 n78
theorem n80 : Good false 282853376 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n70 n79
theorem n81 : Good false 231211008 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n56 n80
theorem g77 : Good false 160202752 2004877312 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c77 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g78 : Good false 160202752 2004877312 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c78 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n82 : Good false 160202752 2004877312 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g77 g78
theorem g79 : Good false 160202752 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c79 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n83 : Good false 160202752 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g79 n82
theorem g80 : Good false 169885696 2004877312 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c80 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g81 : Good false 176340992 2004877312 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c81 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n84 : Good false 173113344 2004877312 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g80 g81
theorem g82 : Good false 173113344 2004877312 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c82 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n85 : Good false 173113344 2004877312 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g82 n84
theorem g83 : Good false 173113344 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c83 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n86 : Good false 173113344 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g83 n85
theorem n87 : Good false 166658048 1996488704 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n83 n86
theorem g84 : Good false 166658048 1996488704 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c84 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n88 : Good false 166658048 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g84 n87
theorem g85 : Good false 166658048 1962934272 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c85 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n89 : Good false 166658048 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g85 n88
theorem g86 : Good false 140836864 1979711488 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c86 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n90 : Good false 153747456 1979711488 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g86 n89
theorem g87 : Good false 153747456 1979711488 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c87 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n91 : Good false 153747456 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g87 n90
theorem g88 : Good false 153747456 1912602624 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c88 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n92 : Good false 153747456 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g88 n91
theorem g89 : Good false 186023936 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c89 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g90 : Good false 198934528 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c90 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n93 : Good false 192479232 1996488704 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g89 g90
theorem g91 : Good false 192479232 1996488704 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c91 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n94 : Good false 192479232 1996488704 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g91 n93
theorem g92 : Good false 192479232 1962934272 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c92 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n95 : Good false 192479232 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g92 n94
theorem g93 : Good false 218300416 1962934272 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c93 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g94 : Good false 218300416 1962934272 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c94 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n96 : Good false 218300416 1962934272 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g93 g94
theorem g95 : Good false 211845120 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c95 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g96 : Good false 224755712 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c96 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n97 : Good false 218300416 1996488704 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g95 g96
theorem g97 : Good false 218300416 1996488704 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c97 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n98 : Good false 218300416 1996488704 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g97 n97
theorem n99 : Good false 218300416 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n96 n98
theorem n100 : Good false 205389824 1979711488 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n95 n99
theorem g98 : Good false 186023936 1988100096 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c98 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g99 : Good false 186023936 2004877312 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c99 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n101 : Good false 186023936 1996488704 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g98 g99
theorem g100 : Good false 198934528 1988100096 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c100 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g101 : Good false 198934528 2004877312 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c101 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n102 : Good false 198934528 1996488704 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g100 g101
theorem n103 : Good false 192479232 1996488704 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n101 n102
theorem g102 : Good false 186023936 2004877312 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c102 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g103 : Good false 186023936 2004877312 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c103 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n104 : Good false 186023936 2004877312 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g102 g103
theorem g104 : Good false 186023936 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c104 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n105 : Good false 186023936 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g104 n104
theorem g105 : Good false 198934528 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c105 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g106 : Good false 198934528 2004877312 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c106 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n106 : Good false 198934528 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g105 g106
theorem n107 : Good false 192479232 1996488704 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n105 n106
theorem n108 : Good false 192479232 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n103 n107
theorem g107 : Good false 192479232 1962934272 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c107 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n109 : Good false 192479232 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g107 n108
theorem g108 : Good false 211845120 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c108 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g109 : Good false 224755712 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c109 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n110 : Good false 218300416 1962934272 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g108 g109
theorem g110 : Good false 224755712 1954545664 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c110 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g111 : Good false 224755712 1971322880 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c111 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n111 : Good false 224755712 1962934272 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g110 g111
theorem g112 : Good false 211845120 1962934272 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c112 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n112 : Good false 218300416 1962934272 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g112 n111
theorem n113 : Good false 218300416 1962934272 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n110 n112
theorem g113 : Good false 211845120 1988100096 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c113 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g114 : Good false 211845120 2004877312 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c114 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n114 : Good false 211845120 1996488704 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g113 g114
theorem g115 : Good false 224755712 1988100096 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c115 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g116 : Good false 224755712 2004877312 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c116 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n115 : Good false 224755712 1996488704 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g115 g116
theorem n116 : Good false 218300416 1996488704 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n114 n115
theorem g117 : Good false 211845120 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c117 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g118 : Good false 211845120 2004877312 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c118 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n117 : Good false 211845120 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g117 g118
theorem g119 : Good false 224755712 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c119 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g120 : Good false 224755712 2004877312 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c120 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n118 : Good false 224755712 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g119 g120
theorem n119 : Good false 218300416 1996488704 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n117 n118
theorem n120 : Good false 218300416 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n116 n119
theorem n121 : Good false 218300416 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n113 n120
theorem n122 : Good false 205389824 1979711488 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n109 n121
theorem n123 : Good false 205389824 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n100 n122
theorem g121 : Good false 205389824 1912602624 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c121 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n124 : Good false 205389824 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g121 n123
theorem n125 : Good false 179568640 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n92 n124
theorem g122 : Good false 147292160 2004877312 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c122 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g123 : Good false 147292160 2004877312 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c123 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n126 : Good false 147292160 2004877312 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g122 g123
theorem g124 : Good false 147292160 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c124 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n127 : Good false 147292160 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g124 n126
theorem g125 : Good false 134381568 1996488704 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c125 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n128 : Good false 140836864 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g125 n127
theorem g126 : Good false 140836864 1996488704 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c126 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n129 : Good false 140836864 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g126 n128
theorem g127 : Good false 140836864 1962934272 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c127 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n130 : Good false 140836864 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g127 n129
theorem g128 : Good false 156975104 2004877312 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c128 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g129 : Good false 163430400 2004877312 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c129 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n131 : Good false 160202752 2004877312 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g128 g129
theorem g130 : Good false 156975104 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c130 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g131 : Good false 163430400 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c131 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n132 : Good false 160202752 2004877312 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g130 g131
theorem n133 : Good false 160202752 2004877312 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n131 n132
theorem g132 : Good false 160202752 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c132 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n134 : Good false 160202752 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g132 n133
theorem g133 : Good false 169885696 2004877312 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c133 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g134 : Good false 176340992 2004877312 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c134 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n135 : Good false 173113344 2004877312 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g133 g134
theorem g135 : Good false 169885696 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c135 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g136 : Good false 176340992 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c136 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n136 : Good false 173113344 2004877312 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g135 g136
theorem n137 : Good false 173113344 2004877312 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n135 n136
theorem g137 : Good false 173113344 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c137 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n138 : Good false 173113344 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g137 n137
theorem n139 : Good false 166658048 1996488704 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n134 n138
theorem g138 : Good false 156975104 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c138 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g139 : Good false 163430400 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c139 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n140 : Good false 160202752 2004877312 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g138 g139
theorem g140 : Good false 156975104 2000683008 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c140 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g141 : Good false 156975104 2009071616 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c141 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n141 : Good false 156975104 2004877312 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g140 g141
theorem g142 : Good false 163430400 2004877312 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c142 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n142 : Good false 160202752 2004877312 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n141 g142
theorem n143 : Good false 160202752 2004877312 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n140 n142
theorem g143 : Good false 160202752 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c143 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n144 : Good false 160202752 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g143 n143
theorem g144 : Good false 173113344 1988100096 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c144 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g145 : Good false 173113344 1988100096 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c145 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n145 : Good false 173113344 1988100096 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g144 g145
theorem g146 : Good false 169885696 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c146 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g147 : Good false 176340992 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c147 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n146 : Good false 173113344 2004877312 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g146 g147
theorem g148 : Good false 169885696 2004877312 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c148 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g149 : Good false 176340992 2004877312 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c149 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n147 : Good false 173113344 2004877312 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g148 g149
theorem n148 : Good false 173113344 2004877312 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n146 n147
theorem n149 : Good false 173113344 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n145 n148
theorem n150 : Good false 166658048 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n144 n149
theorem n151 : Good false 166658048 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n139 n150
theorem g150 : Good false 166658048 1962934272 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c150 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n152 : Good false 166658048 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g150 n151
theorem n153 : Good false 153747456 1979711488 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n130 n152
theorem g151 : Good false 147292160 2004877312 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c151 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g152 : Good false 147292160 2004877312 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c152 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n154 : Good false 147292160 2004877312 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g151 g152
theorem g153 : Good false 147292160 1988100096 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c153 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n155 : Good false 147292160 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g153 n154
theorem g154 : Good false 134381568 1996488704 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c154 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n156 : Good false 140836864 1996488704 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g154 n155
theorem g155 : Good false 147292160 2004877312 2122317824 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c155 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g156 : Good false 147292160 2004877312 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c156 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n157 : Good false 147292160 2004877312 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g155 g156
theorem g157 : Good false 147292160 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c157 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n158 : Good false 147292160 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g157 n157
theorem g158 : Good false 134381568 1996488704 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c158 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n159 : Good false 140836864 1996488704 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g158 n158
theorem n160 : Good false 140836864 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n156 n159
theorem g159 : Good false 140836864 1962934272 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c159 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n161 : Good false 140836864 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g159 n160
theorem g160 : Good false 156975104 2004877312 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c160 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g161 : Good false 163430400 2004877312 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c161 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n162 : Good false 160202752 2004877312 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g160 g161
theorem g162 : Good false 156975104 2004877312 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c162 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g163 : Good false 163430400 2004877312 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c163 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n163 : Good false 160202752 2004877312 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g162 g163
theorem n164 : Good false 160202752 2004877312 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n162 n163
theorem g164 : Good false 160202752 1988100096 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c164 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n165 : Good false 160202752 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g164 n164
theorem g165 : Good false 173113344 1988100096 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c165 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g166 : Good false 173113344 1988100096 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c166 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n166 : Good false 173113344 1988100096 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g165 g166
theorem g167 : Good false 169885696 2004877312 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c167 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g168 : Good false 176340992 2004877312 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c168 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n167 : Good false 173113344 2004877312 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g167 g168
theorem g169 : Good false 169885696 2004877312 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c169 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g170 : Good false 176340992 2004877312 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c170 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n168 : Good false 173113344 2004877312 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g169 g170
theorem n169 : Good false 173113344 2004877312 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n167 n168
theorem n170 : Good false 173113344 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n166 n169
theorem n171 : Good false 166658048 1996488704 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n165 n170
theorem g171 : Good false 156975104 2004877312 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c171 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g172 : Good false 163430400 2004877312 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c172 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n172 : Good false 160202752 2004877312 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g171 g172
theorem g173 : Good false 156975104 2004877312 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c173 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g174 : Good false 163430400 2004877312 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c174 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n173 : Good false 160202752 2004877312 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g173 g174
theorem n174 : Good false 160202752 2004877312 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n172 n173
theorem g175 : Good false 160202752 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c175 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n175 : Good false 160202752 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g175 n174
theorem g176 : Good false 173113344 2004877312 2122317824 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c176 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g177 : Good false 173113344 2004877312 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c177 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n176 : Good false 173113344 2004877312 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g176 g177
theorem g178 : Good false 173113344 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c178 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n177 : Good false 173113344 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g178 n176
theorem n178 : Good false 166658048 1996488704 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n175 n177
theorem n179 : Good false 166658048 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n171 n178
theorem g179 : Good false 166658048 1962934272 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c179 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n180 : Good false 166658048 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g179 n179
theorem n181 : Good false 153747456 1979711488 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n161 n180
theorem n182 : Good false 153747456 1979711488 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n153 n181
theorem g180 : Good false 153747456 1912602624 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c180 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n183 : Good false 153747456 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g180 n182
theorem g181 : Good false 192479232 1962934272 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g182 : Good false 192479232 1962934272 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c182 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n184 : Good false 192479232 1962934272 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g181 g182
theorem g183 : Good false 186023936 1988100096 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c183 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g184 : Good false 186023936 1988100096 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c184 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n185 : Good false 186023936 1988100096 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g183 g184
theorem g185 : Good false 182796288 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c185 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g186 : Good false 189251584 2004877312 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c186 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n186 : Good false 186023936 2004877312 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g185 g186
theorem g187 : Good false 186023936 2004877312 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c187 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n187 : Good false 186023936 2004877312 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g187 n186
theorem n188 : Good false 186023936 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n185 n187
theorem g188 : Good false 198934528 2004877312 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c188 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g189 : Good false 198934528 2004877312 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c189 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n189 : Good false 198934528 2004877312 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g188 g189
theorem g190 : Good false 198934528 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c190 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n190 : Good false 198934528 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g190 n189
theorem n191 : Good false 192479232 1996488704 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n188 n190
theorem g191 : Good false 186023936 1988100096 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c191 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g192 : Good false 186023936 1988100096 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c192 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n192 : Good false 186023936 1988100096 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g191 g192
theorem g193 : Good false 182796288 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c193 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g194 : Good false 189251584 2004877312 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c194 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n193 : Good false 186023936 2004877312 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g193 g194
theorem g195 : Good false 182796288 2004877312 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c195 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g196 : Good false 189251584 2004877312 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c196 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n194 : Good false 186023936 2004877312 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g195 g196
theorem n195 : Good false 186023936 2004877312 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n193 n194
theorem n196 : Good false 186023936 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n192 n195
theorem g197 : Good false 198934528 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c197 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g198 : Good false 198934528 2004877312 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c198 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n197 : Good false 198934528 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g197 g198
theorem n198 : Good false 192479232 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n196 n197
theorem n199 : Good false 192479232 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n191 n198
theorem n200 : Good false 192479232 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n184 n199
theorem g199 : Good false 211845120 1954545664 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c199 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g200 : Good false 211845120 1971322880 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c200 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n201 : Good false 211845120 1962934272 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g199 g200
theorem g201 : Good false 224755712 1954545664 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c201 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g202 : Good false 224755712 1971322880 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c202 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n202 : Good false 224755712 1962934272 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g201 g202
theorem n203 : Good false 218300416 1962934272 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n201 n202
theorem g203 : Good false 211845120 1954545664 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c203 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g204 : Good false 211845120 1971322880 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c204 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n204 : Good false 211845120 1962934272 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g203 g204
theorem g205 : Good false 224755712 1954545664 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c205 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g206 : Good false 224755712 1971322880 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c206 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n205 : Good false 224755712 1962934272 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g205 g206
theorem n206 : Good false 218300416 1962934272 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n204 n205
theorem n207 : Good false 218300416 1962934272 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n203 n206
theorem g207 : Good false 211845120 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c207 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g208 : Good false 211845120 2004877312 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c208 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n208 : Good false 211845120 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g207 g208
theorem g209 : Good false 224755712 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c209 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g210 : Good false 224755712 2004877312 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c210 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n209 : Good false 224755712 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g209 g210
theorem n210 : Good false 218300416 1996488704 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n208 n209
theorem g211 : Good false 211845120 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c211 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g212 : Good false 211845120 2004877312 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c212 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n211 : Good false 211845120 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g211 g212
theorem g213 : Good false 224755712 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c213 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g214 : Good false 224755712 2004877312 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c214 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n212 : Good false 224755712 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g213 g214
theorem n213 : Good false 218300416 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n211 n212
theorem n214 : Good false 218300416 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n210 n213
theorem n215 : Good false 218300416 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n207 n214
theorem n216 : Good false 205389824 1979711488 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n200 n215
theorem g215 : Good false 186023936 1962934272 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c215 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g216 : Good false 198934528 1962934272 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c216 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n217 : Good false 192479232 1962934272 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g215 g216
theorem g217 : Good false 186023936 1962934272 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c217 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g218 : Good false 198934528 1962934272 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c218 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n218 : Good false 192479232 1962934272 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g217 g218
theorem n219 : Good false 192479232 1962934272 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n217 n218
theorem g219 : Good false 186023936 1988100096 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c219 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g220 : Good false 186023936 1988100096 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c220 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n220 : Good false 186023936 1988100096 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g219 g220
theorem g221 : Good false 186023936 2004877312 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c221 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g222 : Good false 186023936 2004877312 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c222 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n221 : Good false 186023936 2004877312 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g221 g222
theorem n222 : Good false 186023936 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n220 n221
theorem g223 : Good false 198934528 1988100096 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c223 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g224 : Good false 198934528 2004877312 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c224 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n223 : Good false 198934528 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g223 g224
theorem n224 : Good false 192479232 1996488704 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n222 n223
theorem g225 : Good false 186023936 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c225 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g226 : Good false 186023936 2004877312 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c226 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n225 : Good false 186023936 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g225 g226
theorem g227 : Good false 198934528 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c227 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g228 : Good false 198934528 2004877312 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c228 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n226 : Good false 198934528 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g227 g228
theorem n227 : Good false 192479232 1996488704 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n225 n226
theorem n228 : Good false 192479232 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n224 n227
theorem n229 : Good false 192479232 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n219 n228
theorem g229 : Good false 211845120 1954545664 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c229 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g230 : Good false 211845120 1971322880 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c230 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n230 : Good false 211845120 1962934272 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g229 g230
theorem g231 : Good false 224755712 1954545664 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c231 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g232 : Good false 224755712 1971322880 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c232 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n231 : Good false 224755712 1962934272 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g231 g232
theorem n232 : Good false 218300416 1962934272 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n230 n231
theorem g233 : Good false 211845120 1962934272 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c233 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g234 : Good false 224755712 1962934272 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c234 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n233 : Good false 218300416 1962934272 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g233 g234
theorem n234 : Good false 218300416 1962934272 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n232 n233
theorem g235 : Good false 211845120 1988100096 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c235 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g236 : Good false 211845120 2004877312 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c236 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n235 : Good false 211845120 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g235 g236
theorem g237 : Good false 224755712 1988100096 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c237 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g238 : Good false 224755712 2004877312 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c238 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n236 : Good false 224755712 1996488704 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g237 g238
theorem n237 : Good false 218300416 1996488704 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n235 n236
theorem g239 : Good false 211845120 1988100096 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c239 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g240 : Good false 211845120 2004877312 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c240 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n238 : Good false 211845120 1996488704 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g239 g240
theorem g241 : Good false 224755712 1996488704 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c241 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n239 : Good false 218300416 1996488704 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n238 g241
theorem n240 : Good false 218300416 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n237 n239
theorem n241 : Good false 218300416 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n234 n240
theorem n242 : Good false 205389824 1979711488 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n229 n241
theorem n243 : Good false 205389824 1979711488 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n216 n242
theorem g242 : Good false 205389824 1912602624 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c242 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n244 : Good false 205389824 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g242 n243
theorem n245 : Good false 179568640 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n183 n244
theorem n246 : Good false 179568640 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n125 n245
theorem g243 : Good false 140836864 2030043136 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c243 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g244 : Good false 140836864 2063597568 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c244 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n247 : Good false 140836864 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g243 g244
theorem g245 : Good false 166658048 2030043136 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c245 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g246 : Good false 166658048 2063597568 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c246 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n248 : Good false 166658048 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g245 g246
theorem n249 : Good false 153747456 2046820352 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n247 n248
theorem g247 : Good false 134381568 2030043136 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c247 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g248 : Good false 147292160 2030043136 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c248 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n250 : Good false 140836864 2030043136 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g247 g248
theorem g249 : Good false 137609216 2034237440 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c249 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g250 : Good false 137609216 2042626048 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c250 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n251 : Good false 137609216 2038431744 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g249 g250
theorem g251 : Good false 131153920 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c251 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n252 : Good false 134381568 2038431744 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g251 n251
theorem g252 : Good false 134381568 2038431744 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c252 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n253 : Good false 134381568 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g252 n252
theorem g253 : Good false 134381568 2021654528 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c253 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n254 : Good false 134381568 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g253 n253
theorem g254 : Good false 144064512 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c254 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g255 : Good false 150519808 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c255 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n255 : Good false 147292160 2021654528 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g254 g255
theorem g256 : Good false 147292160 2021654528 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c256 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n256 : Good false 147292160 2021654528 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g256 n255
theorem g257 : Good false 144064512 2034237440 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c257 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g258 : Good false 144064512 2042626048 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c258 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n257 : Good false 144064512 2038431744 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g257 g258
theorem g259 : Good false 150519808 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c259 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n258 : Good false 147292160 2038431744 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n257 g259
theorem g260 : Good false 147292160 2038431744 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c260 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n259 : Good false 147292160 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g260 n258
theorem n260 : Good false 147292160 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n256 n259
theorem n261 : Good false 140836864 2030043136 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n254 n260
theorem n262 : Good false 140836864 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n250 n261
theorem g261 : Good false 134381568 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c261 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g262 : Good false 134381568 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c262 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n263 : Good false 134381568 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g261 g262
theorem g263 : Good false 147292160 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c263 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g264 : Good false 147292160 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c264 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n264 : Good false 147292160 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g263 g264
theorem n265 : Good false 140836864 2063597568 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n263 n264
theorem g265 : Good false 137609216 2051014656 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c265 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g266 : Good false 137609216 2059403264 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c266 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n266 : Good false 137609216 2055208960 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g265 g266
theorem g267 : Good false 131153920 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c267 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n267 : Good false 134381568 2055208960 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g267 n266
theorem g268 : Good false 134381568 2055208960 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c268 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n268 : Good false 134381568 2055208960 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g268 n267
theorem g269 : Good false 137609216 2067791872 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c269 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g270 : Good false 137609216 2076180480 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c270 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n269 : Good false 137609216 2071986176 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g269 g270
theorem g271 : Good false 131153920 2071986176 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c271 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n270 : Good false 134381568 2071986176 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g271 n269
theorem g272 : Good false 134381568 2071986176 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c272 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n271 : Good false 134381568 2071986176 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g272 n270
theorem n272 : Good false 134381568 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n268 n271
theorem g273 : Good false 144064512 2051014656 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c273 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g274 : Good false 144064512 2059403264 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c274 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n273 : Good false 144064512 2055208960 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g273 g274
theorem g275 : Good false 150519808 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c275 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n274 : Good false 147292160 2055208960 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n273 g275
theorem g276 : Good false 147292160 2055208960 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c276 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n275 : Good false 147292160 2055208960 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g276 n274
theorem g277 : Good false 144064512 2067791872 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c277 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g278 : Good false 144064512 2076180480 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c278 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n276 : Good false 144064512 2071986176 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g277 g278
theorem g279 : Good false 150519808 2067791872 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c279 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g280 : Good false 150519808 2076180480 2004877312 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c280 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n277 : Good false 150519808 2071986176 2004877312 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g279 g280
theorem n278 : Good false 147292160 2071986176 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n276 n277
theorem g281 : Good false 147292160 2071986176 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c281 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n279 : Good false 147292160 2071986176 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g281 n278
theorem n280 : Good false 147292160 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n275 n279
theorem n281 : Good false 140836864 2063597568 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n272 n280
theorem n282 : Good false 140836864 2063597568 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n265 n281
theorem n283 : Good false 140836864 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n262 n282
theorem g282 : Good false 160202752 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c282 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g283 : Good false 160202752 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c283 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n284 : Good false 160202752 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g282 g283
theorem g284 : Good false 173113344 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c284 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g285 : Good false 173113344 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c285 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n285 : Good false 173113344 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g284 g285
theorem n286 : Good false 166658048 2030043136 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n284 n285
theorem g286 : Good false 156975104 2021654528 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c286 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g287 : Good false 163430400 2021654528 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c287 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n287 : Good false 160202752 2021654528 1988100096 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g286 g287
theorem g288 : Good false 156975104 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c288 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g289 : Good false 163430400 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c289 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n288 : Good false 160202752 2021654528 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g288 g289
theorem n289 : Good false 160202752 2021654528 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n287 n288
theorem g290 : Good false 156975104 2038431744 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c290 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g291 : Good false 163430400 2038431744 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c291 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n290 : Good false 160202752 2038431744 1988100096 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g290 g291
theorem g292 : Good false 156975104 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c292 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g293 : Good false 163430400 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c293 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n291 : Good false 160202752 2038431744 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g292 g293
theorem n292 : Good false 160202752 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n290 n291
theorem n293 : Good false 160202752 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n289 n292
theorem g294 : Good false 169885696 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c294 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g295 : Good false 176340992 2021654528 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c295 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n294 : Good false 173113344 2021654528 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g294 g295
theorem g296 : Good false 173113344 2021654528 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c296 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n295 : Good false 173113344 2021654528 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g296 n294
theorem g297 : Good false 169885696 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c297 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g298 : Good false 176340992 2038431744 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c298 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n296 : Good false 173113344 2038431744 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g297 g298
theorem g299 : Good false 173113344 2038431744 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c299 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n297 : Good false 173113344 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g299 n296
theorem n298 : Good false 173113344 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n295 n297
theorem n299 : Good false 166658048 2030043136 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n293 n298
theorem n300 : Good false 166658048 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n286 n299
theorem g300 : Good false 160202752 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c300 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g301 : Good false 160202752 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c301 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n301 : Good false 160202752 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g300 g301
theorem g302 : Good false 173113344 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c302 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g303 : Good false 173113344 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c303 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n302 : Good false 173113344 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g302 g303
theorem n303 : Good false 166658048 2063597568 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n301 n302
theorem g304 : Good false 156975104 2055208960 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c304 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g305 : Good false 163430400 2055208960 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c305 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n304 : Good false 160202752 2055208960 1988100096 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g304 g305
theorem g306 : Good false 156975104 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c306 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g307 : Good false 163430400 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c307 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n305 : Good false 160202752 2055208960 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g306 g307
theorem n306 : Good false 160202752 2055208960 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n304 n305
theorem g308 : Good false 156975104 2071986176 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c308 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g309 : Good false 163430400 2071986176 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c309 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n307 : Good false 160202752 2071986176 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g308 g309
theorem g310 : Good false 160202752 2071986176 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c310 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n308 : Good false 160202752 2071986176 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g310 n307
theorem n309 : Good false 160202752 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n306 n308
theorem g311 : Good false 169885696 2055208960 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c311 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g312 : Good false 176340992 2055208960 1988100096 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c312 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n310 : Good false 173113344 2055208960 1988100096 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g311 g312
theorem g313 : Good false 169885696 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c313 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g314 : Good false 176340992 2055208960 2004877312 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c314 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n311 : Good false 173113344 2055208960 2004877312 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g313 g314
theorem n312 : Good false 173113344 2055208960 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n310 n311
theorem g315 : Good false 173113344 2071986176 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c315 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g316 : Good false 173113344 2071986176 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c316 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n313 : Good false 173113344 2071986176 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g315 g316
theorem n314 : Good false 173113344 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n312 n313
theorem n315 : Good false 166658048 2063597568 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n309 n314
theorem n316 : Good false 166658048 2063597568 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n303 n315
theorem n317 : Good false 166658048 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n300 n316
theorem n318 : Good false 153747456 2046820352 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n283 n317
theorem n319 : Good false 153747456 2046820352 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n249 n318
theorem g317 : Good false 140836864 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c317 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g318 : Good false 140836864 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c318 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n320 : Good false 140836864 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g317 g318
theorem g319 : Good false 166658048 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c319 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g320 : Good false 166658048 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c320 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n321 : Good false 166658048 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g319 g320
theorem n322 : Good false 153747456 2113929216 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n320 n321
theorem g321 : Good false 134381568 2088763392 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c321 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g322 : Good false 134381568 2088763392 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c322 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n323 : Good false 134381568 2088763392 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g321 g322
theorem g323 : Good false 134381568 2105540608 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c323 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n324 : Good false 134381568 2097152000 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n323 g323
theorem g324 : Good false 147292160 2088763392 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c324 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g325 : Good false 147292160 2105540608 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c325 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n325 : Good false 147292160 2097152000 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g324 g325
theorem n326 : Good false 140836864 2097152000 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n324 n325
theorem g326 : Good false 140836864 2097152000 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c326 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n327 : Good false 140836864 2097152000 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g326 n326
theorem g327 : Good false 134381568 2122317824 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c327 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g328 : Good false 134381568 2139095040 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c328 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n328 : Good false 134381568 2130706432 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g327 g328
theorem g329 : Good false 147292160 2122317824 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c329 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g330 : Good false 147292160 2139095040 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c330 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n329 : Good false 147292160 2130706432 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g329 g330
theorem n330 : Good false 140836864 2130706432 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n328 n329
theorem g331 : Good false 140836864 2130706432 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c331 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n331 : Good false 140836864 2130706432 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g331 n330
theorem n332 : Good false 140836864 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n327 n331
theorem g332 : Good false 160202752 2088763392 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c332 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g333 : Good false 160202752 2105540608 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c333 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n333 : Good false 160202752 2097152000 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g332 g333
theorem g334 : Good false 173113344 2088763392 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c334 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g335 : Good false 173113344 2105540608 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c335 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n334 : Good false 173113344 2097152000 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g334 g335
theorem n335 : Good false 166658048 2097152000 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n333 n334
theorem g336 : Good false 166658048 2097152000 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c336 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n336 : Good false 166658048 2097152000 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g336 n335
theorem g337 : Good false 160202752 2122317824 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c337 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g338 : Good false 160202752 2139095040 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c338 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n337 : Good false 160202752 2130706432 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g337 g338
theorem g339 : Good false 173113344 2122317824 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c339 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g340 : Good false 173113344 2139095040 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c340 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n338 : Good false 173113344 2130706432 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g339 g340
theorem n339 : Good false 166658048 2130706432 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n337 n338
theorem g341 : Good false 166658048 2130706432 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c341 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n340 : Good false 166658048 2130706432 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g341 n339
theorem n341 : Good false 166658048 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n336 n340
theorem n342 : Good false 153747456 2113929216 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n332 n341
theorem n343 : Good false 153747456 2113929216 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n322 n342
theorem n344 : Good false 153747456 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n319 n343
theorem g342 : Good false 186023936 2030043136 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c342 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g343 : Good false 198934528 2030043136 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c343 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n345 : Good false 192479232 2030043136 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g342 g343
theorem g344 : Good false 192479232 2030043136 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c344 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n346 : Good false 192479232 2030043136 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g344 n345
theorem g345 : Good false 192479232 2063597568 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c345 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g346 : Good false 192479232 2063597568 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c346 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n347 : Good false 192479232 2063597568 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g345 g346
theorem n348 : Good false 192479232 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n346 n347
theorem g347 : Good false 211845120 2021654528 1929379840 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c347 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g348 : Good false 211845120 2038431744 1929379840 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c348 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n349 : Good false 211845120 2030043136 1929379840 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g347 g348
theorem g349 : Good false 224755712 2021654528 1929379840 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c349 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g350 : Good false 224755712 2038431744 1929379840 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c350 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n350 : Good false 224755712 2030043136 1929379840 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g349 g350
theorem n351 : Good false 218300416 2030043136 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n349 n350
theorem g351 : Good false 218300416 2030043136 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c351 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n352 : Good false 218300416 2030043136 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g351 n351
theorem g352 : Good false 218300416 2063597568 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c352 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g353 : Good false 218300416 2063597568 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c353 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n353 : Good false 218300416 2063597568 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g352 g353
theorem n354 : Good false 218300416 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n352 n353
theorem n355 : Good false 205389824 2046820352 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n348 n354
theorem g354 : Good false 186023936 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c354 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g355 : Good false 186023936 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c355 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n356 : Good false 186023936 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g354 g355
theorem g356 : Good false 198934528 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c356 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g357 : Good false 198934528 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c357 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n357 : Good false 198934528 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g356 g357
theorem n358 : Good false 192479232 2030043136 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n356 n357
theorem g358 : Good false 186023936 2021654528 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c358 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g359 : Good false 186023936 2021654528 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c359 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n359 : Good false 186023936 2021654528 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g358 g359
theorem g360 : Good false 186023936 2038431744 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c360 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g361 : Good false 186023936 2038431744 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c361 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n360 : Good false 186023936 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g360 g361
theorem n361 : Good false 186023936 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n359 n360
theorem g362 : Good false 198934528 2038431744 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c362 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g363 : Good false 198934528 2038431744 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c363 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n362 : Good false 198934528 2038431744 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g362 g363
theorem g364 : Good false 198934528 2021654528 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c364 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n363 : Good false 198934528 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g364 n362
theorem n364 : Good false 192479232 2030043136 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n361 n363
theorem n365 : Good false 192479232 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n358 n364
theorem g365 : Good false 186023936 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c365 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g366 : Good false 186023936 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c366 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n366 : Good false 186023936 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g365 g366
theorem g367 : Good false 198934528 2055208960 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c367 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g368 : Good false 198934528 2071986176 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c368 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n367 : Good false 198934528 2063597568 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g367 g368
theorem n368 : Good false 192479232 2063597568 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n366 n367
theorem g369 : Good false 186023936 2055208960 1988100096 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c369 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g370 : Good false 186023936 2055208960 2004877312 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c370 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n369 : Good false 186023936 2055208960 1996488704 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g369 g370
theorem g371 : Good false 186023936 2071986176 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c371 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n370 : Good false 186023936 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n369 g371
theorem g372 : Good false 198934528 2055208960 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c372 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g373 : Good false 198934528 2071986176 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c373 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n371 : Good false 198934528 2063597568 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g372 g373
theorem n372 : Good false 192479232 2063597568 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n370 n371
theorem n373 : Good false 192479232 2063597568 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n368 n372
theorem n374 : Good false 192479232 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n365 n373
theorem g374 : Good false 211845120 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c374 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g375 : Good false 211845120 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c375 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n375 : Good false 211845120 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g374 g375
theorem g376 : Good false 224755712 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c376 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g377 : Good false 224755712 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c377 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n376 : Good false 224755712 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g376 g377
theorem n377 : Good false 218300416 2030043136 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n375 n376
theorem g378 : Good false 211845120 2021654528 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c378 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g379 : Good false 211845120 2038431744 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c379 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n378 : Good false 211845120 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g378 g379
theorem g380 : Good false 224755712 2021654528 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c380 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g381 : Good false 224755712 2038431744 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c381 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n379 : Good false 224755712 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g380 g381
theorem n380 : Good false 218300416 2030043136 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n378 n379
theorem n381 : Good false 218300416 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n377 n380
theorem g382 : Good false 211845120 2063597568 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c382 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g383 : Good false 224755712 2063597568 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c383 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n382 : Good false 218300416 2063597568 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g382 g383
theorem g384 : Good false 211845120 2063597568 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c384 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g385 : Good false 224755712 2063597568 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c385 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n383 : Good false 218300416 2063597568 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g384 g385
theorem n384 : Good false 218300416 2063597568 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n382 n383
theorem n385 : Good false 218300416 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n381 n384
theorem n386 : Good false 205389824 2046820352 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n374 n385
theorem n387 : Good false 205389824 2046820352 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n355 n386
theorem g386 : Good false 192479232 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c386 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g387 : Good false 192479232 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c387 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n388 : Good false 192479232 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g386 g387
theorem g388 : Good false 218300416 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c388 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g389 : Good false 218300416 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c389 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n389 : Good false 218300416 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g388 g389
theorem n390 : Good false 205389824 2113929216 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n388 n389
theorem g390 : Good false 186023936 2097152000 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c390 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g391 : Good false 198934528 2097152000 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c391 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n391 : Good false 192479232 2097152000 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g390 g391
theorem g392 : Good false 186023936 2097152000 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c392 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g393 : Good false 198934528 2097152000 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c393 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n392 : Good false 192479232 2097152000 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g392 g393
theorem n393 : Good false 192479232 2097152000 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n391 n392
theorem g394 : Good false 186023936 2130706432 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c394 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g395 : Good false 198934528 2130706432 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c395 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n394 : Good false 192479232 2130706432 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g394 g395
theorem g396 : Good false 186023936 2130706432 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c396 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g397 : Good false 198934528 2130706432 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c397 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n395 : Good false 192479232 2130706432 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g396 g397
theorem n396 : Good false 192479232 2130706432 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n394 n395
theorem n397 : Good false 192479232 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n393 n396
theorem g398 : Good false 218300416 2097152000 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c398 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g399 : Good false 218300416 2097152000 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c399 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n398 : Good false 218300416 2097152000 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g398 g399
theorem g400 : Good false 211845120 2130706432 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c400 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g401 : Good false 224755712 2130706432 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c401 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n399 : Good false 218300416 2130706432 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g400 g401
theorem g402 : Good false 218300416 2130706432 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c402 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n400 : Good false 218300416 2130706432 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g402 n399
theorem n401 : Good false 218300416 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n398 n400
theorem n402 : Good false 205389824 2113929216 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n397 n401
theorem n403 : Good false 205389824 2113929216 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n390 n402
theorem n404 : Good false 205389824 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n387 n403
theorem n405 : Good false 179568640 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n344 n404
theorem g403 : Good false 131153920 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c403 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g404 : Good false 137609216 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c404 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n406 : Good false 134381568 2021654528 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g403 g404
theorem g405 : Good false 134381568 2021654528 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c405 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n407 : Good false 134381568 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g405 n406
theorem g406 : Good false 131153920 2034237440 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c406 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g407 : Good false 131153920 2042626048 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c407 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n408 : Good false 131153920 2038431744 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g406 g407
theorem g408 : Good false 137609216 2034237440 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c408 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g409 : Good false 137609216 2042626048 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c409 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n409 : Good false 137609216 2038431744 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g408 g409
theorem n410 : Good false 134381568 2038431744 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n408 n409
theorem g410 : Good false 131153920 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c410 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g411 : Good false 131153920 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c411 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n411 : Good false 131153920 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g410 g411
theorem g412 : Good false 137609216 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c412 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g413 : Good false 137609216 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c413 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n412 : Good false 137609216 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g412 g413
theorem n413 : Good false 134381568 2038431744 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n411 n412
theorem n414 : Good false 134381568 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n410 n413
theorem n415 : Good false 134381568 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n407 n414
theorem g414 : Good false 144064512 2017460224 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c414 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g415 : Good false 144064512 2025848832 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c415 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n416 : Good false 144064512 2021654528 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g414 g415
theorem g416 : Good false 150519808 2017460224 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c416 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g417 : Good false 150519808 2025848832 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c417 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n417 : Good false 150519808 2021654528 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g416 g417
theorem n418 : Good false 147292160 2021654528 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n416 n417
theorem g418 : Good false 144064512 2017460224 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c418 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g419 : Good false 144064512 2025848832 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c419 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n419 : Good false 144064512 2021654528 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g418 g419
theorem g420 : Good false 150519808 2017460224 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c420 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g421 : Good false 150519808 2025848832 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c421 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n420 : Good false 150519808 2021654528 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g420 g421
theorem n421 : Good false 147292160 2021654528 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n419 n420
theorem n422 : Good false 147292160 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n418 n421
theorem g422 : Good false 144064512 2034237440 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c422 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g423 : Good false 144064512 2042626048 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c423 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n423 : Good false 144064512 2038431744 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g422 g423
theorem g424 : Good false 150519808 2034237440 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c424 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g425 : Good false 150519808 2042626048 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c425 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n424 : Good false 150519808 2038431744 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g424 g425
theorem n425 : Good false 147292160 2038431744 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n423 n424
theorem g426 : Good false 144064512 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c426 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g427 : Good false 144064512 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c427 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n426 : Good false 144064512 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g426 g427
theorem g428 : Good false 150519808 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c428 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g429 : Good false 150519808 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c429 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n427 : Good false 150519808 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g428 g429
theorem n428 : Good false 147292160 2038431744 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n426 n427
theorem n429 : Good false 147292160 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n425 n428
theorem n430 : Good false 147292160 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n422 n429
theorem n431 : Good false 140836864 2030043136 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n415 n430
theorem g430 : Good false 131153920 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c430 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g431 : Good false 137609216 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c431 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n432 : Good false 134381568 2021654528 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g430 g431
theorem g432 : Good false 137609216 2017460224 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c432 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g433 : Good false 137609216 2025848832 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c433 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n433 : Good false 137609216 2021654528 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g432 g433
theorem g434 : Good false 131153920 2021654528 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c434 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n434 : Good false 134381568 2021654528 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g434 n433
theorem n435 : Good false 134381568 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n432 n434
theorem g435 : Good false 131153920 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c435 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g436 : Good false 131153920 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c436 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n436 : Good false 131153920 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g435 g436
theorem g437 : Good false 137609216 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c437 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g438 : Good false 137609216 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c438 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n437 : Good false 137609216 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g437 g438
theorem n438 : Good false 134381568 2038431744 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n436 n437
theorem g439 : Good false 131153920 2034237440 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c439 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g440 : Good false 131153920 2034237440 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c440 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n439 : Good false 131153920 2034237440 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g439 g440
theorem g441 : Good false 131153920 2042626048 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c441 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g442 : Good false 131153920 2042626048 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c442 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n440 : Good false 131153920 2042626048 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g441 g442
theorem n441 : Good false 131153920 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n439 n440
theorem g443 : Good false 137609216 2034237440 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c443 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g444 : Good false 137609216 2042626048 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c444 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n442 : Good false 137609216 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g443 g444
theorem n443 : Good false 134381568 2038431744 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n441 n442
theorem n444 : Good false 134381568 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n438 n443
theorem n445 : Good false 134381568 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n435 n444
theorem g445 : Good false 144064512 2017460224 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c445 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g446 : Good false 144064512 2025848832 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c446 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n446 : Good false 144064512 2021654528 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g445 g446
theorem g447 : Good false 150519808 2017460224 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c447 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g448 : Good false 150519808 2025848832 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c448 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n447 : Good false 150519808 2021654528 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g447 g448
theorem n448 : Good false 147292160 2021654528 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n446 n447
theorem g449 : Good false 144064512 2017460224 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c449 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g450 : Good false 144064512 2025848832 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c450 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n449 : Good false 144064512 2021654528 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g449 g450
theorem g451 : Good false 150519808 2017460224 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c451 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g452 : Good false 150519808 2025848832 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c452 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n450 : Good false 150519808 2021654528 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g451 g452
theorem n451 : Good false 147292160 2021654528 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n449 n450
theorem n452 : Good false 147292160 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n448 n451
theorem g453 : Good false 144064512 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c453 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g454 : Good false 144064512 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c454 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n453 : Good false 144064512 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g453 g454
theorem g455 : Good false 150519808 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c455 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g456 : Good false 150519808 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c456 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n454 : Good false 150519808 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g455 g456
theorem n455 : Good false 147292160 2038431744 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n453 n454
theorem g457 : Good false 144064512 2034237440 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c457 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g458 : Good false 144064512 2042626048 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c458 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n456 : Good false 144064512 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g457 g458
theorem g459 : Good false 150519808 2034237440 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c459 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g460 : Good false 150519808 2042626048 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c460 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n457 : Good false 150519808 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g459 g460
theorem n458 : Good false 147292160 2038431744 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n456 n457
theorem n459 : Good false 147292160 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n455 n458
theorem n460 : Good false 147292160 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n452 n459
theorem n461 : Good false 140836864 2030043136 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n445 n460
theorem n462 : Good false 140836864 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n431 n461
theorem g461 : Good false 131153920 2051014656 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c461 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g462 : Good false 131153920 2059403264 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c462 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n463 : Good false 131153920 2055208960 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g461 g462
theorem g463 : Good false 137609216 2051014656 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c463 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g464 : Good false 137609216 2059403264 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c464 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n464 : Good false 137609216 2055208960 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g463 g464
theorem n465 : Good false 134381568 2055208960 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n463 n464
theorem g465 : Good false 131153920 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c465 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g466 : Good false 131153920 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c466 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n466 : Good false 131153920 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g465 g466
theorem g467 : Good false 137609216 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c467 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g468 : Good false 137609216 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c468 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n467 : Good false 137609216 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g467 g468
theorem n468 : Good false 134381568 2055208960 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n466 n467
theorem n469 : Good false 134381568 2055208960 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n465 n468
theorem g469 : Good false 131153920 2067791872 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c469 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g470 : Good false 131153920 2076180480 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c470 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n470 : Good false 131153920 2071986176 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g469 g470
theorem g471 : Good false 137609216 2067791872 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c471 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g472 : Good false 137609216 2076180480 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c472 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n471 : Good false 137609216 2071986176 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g471 g472
theorem n472 : Good false 134381568 2071986176 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n470 n471
theorem g473 : Good false 131153920 2067791872 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c473 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g474 : Good false 131153920 2076180480 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c474 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n473 : Good false 131153920 2071986176 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g473 g474
theorem g475 : Good false 137609216 2067791872 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c475 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g476 : Good false 137609216 2076180480 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c476 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n474 : Good false 137609216 2071986176 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g475 g476
theorem n475 : Good false 134381568 2071986176 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n473 n474
theorem n476 : Good false 134381568 2071986176 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n472 n475
theorem n477 : Good false 134381568 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n469 n476
theorem g477 : Good false 144064512 2051014656 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c477 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g478 : Good false 144064512 2059403264 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c478 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n478 : Good false 144064512 2055208960 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g477 g478
theorem g479 : Good false 150519808 2051014656 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c479 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g480 : Good false 150519808 2059403264 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c480 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n479 : Good false 150519808 2055208960 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g479 g480
theorem n480 : Good false 147292160 2055208960 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n478 n479
theorem g481 : Good false 144064512 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c481 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g482 : Good false 144064512 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c482 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n481 : Good false 144064512 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g481 g482
theorem g483 : Good false 150519808 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c483 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g484 : Good false 150519808 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c484 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n482 : Good false 150519808 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g483 g484
theorem n483 : Good false 147292160 2055208960 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n481 n482
theorem n484 : Good false 147292160 2055208960 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n480 n483
theorem g485 : Good false 144064512 2067791872 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c485 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g486 : Good false 144064512 2076180480 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c486 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n485 : Good false 144064512 2071986176 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g485 g486
theorem g487 : Good false 150519808 2067791872 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c487 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g488 : Good false 150519808 2076180480 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c488 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n486 : Good false 150519808 2071986176 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g487 g488
theorem n487 : Good false 147292160 2071986176 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n485 n486
theorem g489 : Good false 144064512 2067791872 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c489 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g490 : Good false 144064512 2076180480 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c490 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n488 : Good false 144064512 2071986176 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g489 g490
theorem g491 : Good false 150519808 2067791872 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c491 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g492 : Good false 150519808 2076180480 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c492 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n489 : Good false 150519808 2071986176 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g491 g492
theorem n490 : Good false 147292160 2071986176 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n488 n489
theorem n491 : Good false 147292160 2071986176 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n487 n490
theorem n492 : Good false 147292160 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n484 n491
theorem n493 : Good false 140836864 2063597568 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n477 n492
theorem g493 : Good false 131153920 2059403264 2051014656 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c493 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g494 : Good false 131153920 2059403264 2059403264 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c494 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n494 : Good false 131153920 2059403264 2055208960 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g493 g494
theorem g495 : Good false 131153920 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c495 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n495 : Good false 131153920 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g495 n494
theorem g496 : Good false 137609216 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c496 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g497 : Good false 137609216 2059403264 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c497 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n496 : Good false 137609216 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g496 g497
theorem n497 : Good false 134381568 2055208960 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n495 n496
theorem g498 : Good false 131153920 2051014656 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c498 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g499 : Good false 131153920 2051014656 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c499 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n498 : Good false 131153920 2051014656 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g498 g499
theorem g500 : Good false 131153920 2059403264 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c500 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g501 : Good false 131153920 2059403264 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c501 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n499 : Good false 131153920 2059403264 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g500 g501
theorem n500 : Good false 131153920 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n498 n499
theorem g502 : Good false 137609216 2051014656 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c502 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g503 : Good false 137609216 2059403264 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c503 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n501 : Good false 137609216 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g502 g503
theorem n502 : Good false 134381568 2055208960 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n500 n501
theorem n503 : Good false 134381568 2055208960 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n497 n502
theorem g504 : Good false 131153920 2067791872 2051014656 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c504 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g505 : Good false 131153920 2067791872 2059403264 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c505 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n504 : Good false 131153920 2067791872 2055208960 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g504 g505
theorem g506 : Good false 131153920 2076180480 2051014656 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c506 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g507 : Good false 131153920 2076180480 2059403264 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c507 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n505 : Good false 131153920 2076180480 2055208960 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g506 g507
theorem n506 : Good false 131153920 2071986176 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n504 n505
theorem g508 : Good false 137609216 2067791872 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c508 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g509 : Good false 137609216 2076180480 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c509 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n507 : Good false 137609216 2071986176 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g508 g509
theorem n508 : Good false 134381568 2071986176 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n506 n507
theorem g510 : Good false 131153920 2067791872 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c510 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g511 : Good false 131153920 2067791872 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c511 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n509 : Good false 131153920 2067791872 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g510 g511
theorem g512 : Good false 129540096 2076180480 2076180480 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c512 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g513 : Good false 132767744 2076180480 2076180480 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c513 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n510 : Good false 131153920 2076180480 2076180480 3227648 4194304 4194304 :=
  good_split_t false _ _ _ _ _ _ 1613824 (by decide) g512 g513
theorem g514 : Good false 131153920 2076180480 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c514 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n511 : Good false 131153920 2076180480 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g514 n510
theorem n512 : Good false 131153920 2071986176 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n509 n511
theorem g515 : Good false 137609216 2067791872 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c515 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g516 : Good false 137609216 2076180480 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c516 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n513 : Good false 137609216 2071986176 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g515 g516
theorem n514 : Good false 134381568 2071986176 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n512 n513
theorem n515 : Good false 134381568 2071986176 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n508 n514
theorem n516 : Good false 134381568 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n503 n515
theorem g517 : Good false 144064512 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c517 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g518 : Good false 144064512 2059403264 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c518 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n517 : Good false 144064512 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g517 g518
theorem g519 : Good false 150519808 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c519 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g520 : Good false 150519808 2059403264 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c520 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n518 : Good false 150519808 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g519 g520
theorem n519 : Good false 147292160 2055208960 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n517 n518
theorem g521 : Good false 144064512 2051014656 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c521 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g522 : Good false 144064512 2059403264 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c522 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n520 : Good false 144064512 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g521 g522
theorem g523 : Good false 150519808 2051014656 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c523 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g524 : Good false 150519808 2059403264 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c524 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n521 : Good false 150519808 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g523 g524
theorem n522 : Good false 147292160 2055208960 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n520 n521
theorem n523 : Good false 147292160 2055208960 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n519 n522
theorem g525 : Good false 144064512 2067791872 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c525 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g526 : Good false 144064512 2076180480 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c526 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n524 : Good false 144064512 2071986176 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g525 g526
theorem g527 : Good false 150519808 2067791872 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c527 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g528 : Good false 150519808 2076180480 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c528 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n525 : Good false 150519808 2071986176 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g527 g528
theorem n526 : Good false 147292160 2071986176 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n524 n525
theorem g529 : Good false 144064512 2067791872 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c529 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g530 : Good false 144064512 2076180480 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c530 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n527 : Good false 144064512 2071986176 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g529 g530
theorem g531 : Good false 150519808 2067791872 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c531 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g532 : Good false 150519808 2076180480 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c532 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n528 : Good false 150519808 2071986176 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g531 g532
theorem n529 : Good false 147292160 2071986176 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n527 n528
theorem n530 : Good false 147292160 2071986176 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n526 n529
theorem n531 : Good false 147292160 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n523 n530
theorem n532 : Good false 140836864 2063597568 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n516 n531
theorem n533 : Good false 140836864 2063597568 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n493 n532
theorem n534 : Good false 140836864 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n462 n533
theorem g533 : Good false 156975104 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c533 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g534 : Good false 163430400 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c534 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n535 : Good false 160202752 2021654528 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g533 g534
theorem g535 : Good false 156975104 2017460224 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c535 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g536 : Good false 156975104 2025848832 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c536 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n536 : Good false 156975104 2021654528 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g535 g536
theorem g537 : Good false 163430400 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c537 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n537 : Good false 160202752 2021654528 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n536 g537
theorem n538 : Good false 160202752 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n535 n537
theorem g538 : Good false 156975104 2034237440 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c538 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g539 : Good false 156975104 2042626048 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c539 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n539 : Good false 156975104 2038431744 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g538 g539
theorem g540 : Good false 163430400 2038431744 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c540 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n540 : Good false 160202752 2038431744 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n539 g540
theorem g541 : Good false 156975104 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c541 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g542 : Good false 156975104 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c542 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n541 : Good false 156975104 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g541 g542
theorem g543 : Good false 163430400 2034237440 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c543 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g544 : Good false 163430400 2042626048 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c544 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n542 : Good false 163430400 2038431744 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g543 g544
theorem n543 : Good false 160202752 2038431744 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n541 n542
theorem n544 : Good false 160202752 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n540 n543
theorem n545 : Good false 160202752 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n538 n544
theorem g545 : Good false 169885696 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c545 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g546 : Good false 176340992 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c546 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n546 : Good false 173113344 2021654528 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g545 g546
theorem g547 : Good false 169885696 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c547 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g548 : Good false 176340992 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c548 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n547 : Good false 173113344 2021654528 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g547 g548
theorem n548 : Good false 173113344 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n546 n547
theorem g549 : Good false 169885696 2038431744 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c549 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g550 : Good false 176340992 2038431744 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c550 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n549 : Good false 173113344 2038431744 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g549 g550
theorem g551 : Good false 169885696 2038431744 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c551 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g552 : Good false 176340992 2038431744 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c552 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n550 : Good false 173113344 2038431744 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g551 g552
theorem n551 : Good false 173113344 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n549 n550
theorem n552 : Good false 173113344 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n548 n551
theorem n553 : Good false 166658048 2030043136 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n545 n552
theorem g553 : Good false 156975104 2017460224 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c553 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g554 : Good false 156975104 2025848832 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c554 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n554 : Good false 156975104 2021654528 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g553 g554
theorem g555 : Good false 163430400 2017460224 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c555 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g556 : Good false 163430400 2025848832 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c556 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n555 : Good false 163430400 2021654528 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g555 g556
theorem n556 : Good false 160202752 2021654528 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n554 n555
theorem g557 : Good false 156975104 2017460224 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c557 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g558 : Good false 156975104 2025848832 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c558 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n557 : Good false 156975104 2021654528 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g557 g558
theorem g559 : Good false 163430400 2017460224 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c559 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g560 : Good false 163430400 2025848832 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c560 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n558 : Good false 163430400 2021654528 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g559 g560
theorem n559 : Good false 160202752 2021654528 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n557 n558
theorem n560 : Good false 160202752 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n556 n559
theorem g561 : Good false 156975104 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c561 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g562 : Good false 156975104 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c562 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n561 : Good false 156975104 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g561 g562
theorem g563 : Good false 163430400 2034237440 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c563 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g564 : Good false 163430400 2042626048 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c564 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n562 : Good false 163430400 2038431744 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g563 g564
theorem n563 : Good false 160202752 2038431744 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n561 n562
theorem g565 : Good false 156975104 2034237440 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c565 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g566 : Good false 156975104 2042626048 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c566 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n564 : Good false 156975104 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g565 g566
theorem g567 : Good false 163430400 2034237440 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c567 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g568 : Good false 163430400 2042626048 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c568 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n565 : Good false 163430400 2038431744 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g567 g568
theorem n566 : Good false 160202752 2038431744 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n564 n565
theorem n567 : Good false 160202752 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n563 n566
theorem n568 : Good false 160202752 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n560 n567
theorem g569 : Good false 169885696 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c569 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g570 : Good false 176340992 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c570 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n569 : Good false 173113344 2021654528 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g569 g570
theorem g571 : Good false 169885696 2021654528 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c571 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g572 : Good false 176340992 2021654528 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c572 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n570 : Good false 173113344 2021654528 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g571 g572
theorem n571 : Good false 173113344 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n569 n570
theorem g573 : Good false 169885696 2038431744 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c573 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g574 : Good false 176340992 2038431744 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c574 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n572 : Good false 173113344 2038431744 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g573 g574
theorem g575 : Good false 169885696 2038431744 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c575 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g576 : Good false 176340992 2038431744 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c576 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n573 : Good false 173113344 2038431744 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g575 g576
theorem n574 : Good false 173113344 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n572 n573
theorem n575 : Good false 173113344 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n571 n574
theorem n576 : Good false 166658048 2030043136 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n568 n575
theorem n577 : Good false 166658048 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n553 n576
theorem g577 : Good false 156975104 2051014656 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c577 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g578 : Good false 156975104 2059403264 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c578 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n578 : Good false 156975104 2055208960 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g577 g578
theorem g579 : Good false 163430400 2055208960 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c579 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n579 : Good false 160202752 2055208960 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n578 g579
theorem g580 : Good false 156975104 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c580 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g581 : Good false 156975104 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c581 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n580 : Good false 156975104 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g580 g581
theorem g582 : Good false 163430400 2051014656 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c582 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g583 : Good false 163430400 2059403264 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c583 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n581 : Good false 163430400 2055208960 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g582 g583
theorem n582 : Good false 160202752 2055208960 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n580 n581
theorem n583 : Good false 160202752 2055208960 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n579 n582
theorem g584 : Good false 156975104 2067791872 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c584 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g585 : Good false 156975104 2076180480 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c585 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n584 : Good false 156975104 2071986176 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g584 g585
theorem g586 : Good false 163430400 2071986176 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c586 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n585 : Good false 160202752 2071986176 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n584 g586
theorem g587 : Good false 156975104 2067791872 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c587 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g588 : Good false 156975104 2076180480 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c588 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n586 : Good false 156975104 2071986176 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g587 g588
theorem g589 : Good false 163430400 2071986176 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c589 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n587 : Good false 160202752 2071986176 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n586 g589
theorem n588 : Good false 160202752 2071986176 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n585 n587
theorem n589 : Good false 160202752 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n583 n588
theorem g590 : Good false 169885696 2055208960 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c590 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g591 : Good false 176340992 2055208960 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c591 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n590 : Good false 173113344 2055208960 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g590 g591
theorem g592 : Good false 169885696 2055208960 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c592 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g593 : Good false 176340992 2055208960 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c593 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n591 : Good false 173113344 2055208960 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g592 g593
theorem n592 : Good false 173113344 2055208960 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n590 n591
theorem g594 : Good false 173113344 2071986176 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c594 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g595 : Good false 173113344 2071986176 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c595 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n593 : Good false 173113344 2071986176 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g594 g595
theorem n594 : Good false 173113344 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n592 n593
theorem n595 : Good false 166658048 2063597568 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n589 n594
theorem g596 : Good false 156975104 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c596 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g597 : Good false 156975104 2059403264 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c597 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n596 : Good false 156975104 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g596 g597
theorem g598 : Good false 163430400 2051014656 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c598 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g599 : Good false 163430400 2059403264 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c599 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n597 : Good false 163430400 2055208960 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g598 g599
theorem n598 : Good false 160202752 2055208960 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n596 n597
theorem g600 : Good false 156975104 2051014656 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c600 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g601 : Good false 156975104 2059403264 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c601 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n599 : Good false 156975104 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g600 g601
theorem g602 : Good false 163430400 2051014656 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c602 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g603 : Good false 163430400 2059403264 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c603 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n600 : Good false 163430400 2055208960 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g602 g603
theorem n601 : Good false 160202752 2055208960 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n599 n600
theorem n602 : Good false 160202752 2055208960 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n598 n601
theorem g604 : Good false 156975104 2067791872 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c604 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g605 : Good false 156975104 2076180480 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c605 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n603 : Good false 156975104 2071986176 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g604 g605
theorem g606 : Good false 163430400 2071986176 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c606 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n604 : Good false 160202752 2071986176 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n603 g606
theorem g607 : Good false 156975104 2067791872 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c607 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g608 : Good false 156975104 2076180480 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c608 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n605 : Good false 156975104 2071986176 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g607 g608
theorem g609 : Good false 163430400 2071986176 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c609 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n606 : Good false 160202752 2071986176 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n605 g609
theorem n607 : Good false 160202752 2071986176 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n604 n606
theorem n608 : Good false 160202752 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n602 n607
theorem g610 : Good false 169885696 2055208960 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c610 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g611 : Good false 176340992 2055208960 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c611 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n609 : Good false 173113344 2055208960 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g610 g611
theorem g612 : Good false 169885696 2055208960 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c612 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g613 : Good false 176340992 2055208960 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c613 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n610 : Good false 173113344 2055208960 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g612 g613
theorem n611 : Good false 173113344 2055208960 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n609 n610
theorem g614 : Good false 173113344 2071986176 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c614 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g615 : Good false 173113344 2071986176 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c615 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n612 : Good false 173113344 2071986176 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g614 g615
theorem n613 : Good false 173113344 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n611 n612
theorem n614 : Good false 166658048 2063597568 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n608 n613
theorem n615 : Good false 166658048 2063597568 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n595 n614
theorem n616 : Good false 166658048 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n577 n615
theorem n617 : Good false 153747456 2046820352 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n534 n616
theorem g616 : Good false 137609216 2017460224 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c616 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g617 : Good false 137609216 2025848832 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c617 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n618 : Good false 137609216 2021654528 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g616 g617
theorem g618 : Good false 131153920 2021654528 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c618 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n619 : Good false 134381568 2021654528 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g618 n618
theorem g619 : Good false 137609216 2017460224 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c619 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g620 : Good false 137609216 2025848832 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c620 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n620 : Good false 137609216 2021654528 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g619 g620
theorem g621 : Good false 131153920 2021654528 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c621 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n621 : Good false 134381568 2021654528 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g621 n620
theorem n622 : Good false 134381568 2021654528 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n619 n621
theorem g622 : Good false 131153920 2034237440 2084569088 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c622 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g623 : Good false 131153920 2034237440 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c623 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n623 : Good false 131153920 2034237440 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g622 g623
theorem g624 : Good false 131153920 2042626048 2084569088 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c624 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g625 : Good false 131153920 2042626048 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c625 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n624 : Good false 131153920 2042626048 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g624 g625
theorem n625 : Good false 131153920 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n623 n624
theorem g626 : Good false 137609216 2034237440 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c626 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g627 : Good false 137609216 2042626048 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c627 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n626 : Good false 137609216 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g626 g627
theorem n627 : Good false 134381568 2038431744 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n625 n626
theorem g628 : Good false 131153920 2034237440 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c628 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g629 : Good false 131153920 2042626048 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c629 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n628 : Good false 131153920 2038431744 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g628 g629
theorem g630 : Good false 137609216 2034237440 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c630 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g631 : Good false 137609216 2042626048 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c631 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n629 : Good false 137609216 2038431744 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g630 g631
theorem n630 : Good false 134381568 2038431744 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n628 n629
theorem n631 : Good false 134381568 2038431744 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n627 n630
theorem n632 : Good false 134381568 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n622 n631
theorem g632 : Good false 144064512 2017460224 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c632 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g633 : Good false 144064512 2025848832 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c633 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n633 : Good false 144064512 2021654528 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g632 g633
theorem g634 : Good false 150519808 2017460224 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c634 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g635 : Good false 150519808 2025848832 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c635 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n634 : Good false 150519808 2021654528 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g634 g635
theorem n635 : Good false 147292160 2021654528 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n633 n634
theorem g636 : Good false 144064512 2017460224 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c636 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g637 : Good false 144064512 2025848832 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c637 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n636 : Good false 144064512 2021654528 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g636 g637
theorem g638 : Good false 150519808 2017460224 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c638 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g639 : Good false 150519808 2025848832 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c639 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n637 : Good false 150519808 2021654528 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g638 g639
theorem n638 : Good false 147292160 2021654528 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n636 n637
theorem n639 : Good false 147292160 2021654528 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n635 n638
theorem g640 : Good false 144064512 2034237440 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c640 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g641 : Good false 144064512 2042626048 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c641 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n640 : Good false 144064512 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g640 g641
theorem g642 : Good false 150519808 2034237440 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c642 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g643 : Good false 150519808 2042626048 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c643 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n641 : Good false 150519808 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g642 g643
theorem n642 : Good false 147292160 2038431744 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n640 n641
theorem g644 : Good false 144064512 2034237440 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c644 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g645 : Good false 144064512 2042626048 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c645 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n643 : Good false 144064512 2038431744 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g644 g645
theorem g646 : Good false 150519808 2034237440 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c646 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g647 : Good false 150519808 2042626048 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c647 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n644 : Good false 150519808 2038431744 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g646 g647
theorem n645 : Good false 147292160 2038431744 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n643 n644
theorem n646 : Good false 147292160 2038431744 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n642 n645
theorem n647 : Good false 147292160 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n639 n646
theorem n648 : Good false 140836864 2030043136 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n632 n647
theorem g648 : Good false 137609216 2017460224 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c648 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g649 : Good false 137609216 2025848832 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c649 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n649 : Good false 137609216 2021654528 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g648 g649
theorem g650 : Good false 131153920 2021654528 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c650 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n650 : Good false 134381568 2021654528 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g650 n649
theorem g651 : Good false 137609216 2017460224 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c651 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g652 : Good false 137609216 2025848832 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c652 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n651 : Good false 137609216 2021654528 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g651 g652
theorem g653 : Good false 131153920 2021654528 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c653 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n652 : Good false 134381568 2021654528 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g653 n651
theorem n653 : Good false 134381568 2021654528 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n650 n652
theorem g654 : Good false 131153920 2034237440 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c654 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g655 : Good false 131153920 2042626048 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c655 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n654 : Good false 131153920 2038431744 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g654 g655
theorem g656 : Good false 137609216 2034237440 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c656 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g657 : Good false 137609216 2042626048 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c657 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n655 : Good false 137609216 2038431744 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g656 g657
theorem n656 : Good false 134381568 2038431744 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n654 n655
theorem g658 : Good false 131153920 2034237440 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c658 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g659 : Good false 131153920 2042626048 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c659 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n657 : Good false 131153920 2038431744 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g658 g659
theorem g660 : Good false 137609216 2034237440 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c660 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g661 : Good false 137609216 2042626048 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c661 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n658 : Good false 137609216 2038431744 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g660 g661
theorem n659 : Good false 134381568 2038431744 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n657 n658
theorem n660 : Good false 134381568 2038431744 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n656 n659
theorem n661 : Good false 134381568 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n653 n660
theorem g662 : Good false 144064512 2017460224 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c662 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g663 : Good false 144064512 2025848832 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c663 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n662 : Good false 144064512 2021654528 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g662 g663
theorem g664 : Good false 150519808 2017460224 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c664 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g665 : Good false 150519808 2025848832 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c665 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n663 : Good false 150519808 2021654528 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g664 g665
theorem n664 : Good false 147292160 2021654528 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n662 n663
theorem g666 : Good false 144064512 2017460224 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c666 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g667 : Good false 144064512 2025848832 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c667 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n665 : Good false 144064512 2021654528 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g666 g667
theorem g668 : Good false 150519808 2021654528 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c668 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n666 : Good false 147292160 2021654528 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n665 g668
theorem n667 : Good false 147292160 2021654528 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n664 n666
theorem g669 : Good false 144064512 2034237440 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c669 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g670 : Good false 144064512 2042626048 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c670 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n668 : Good false 144064512 2038431744 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g669 g670
theorem g671 : Good false 150519808 2034237440 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c671 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g672 : Good false 150519808 2042626048 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c672 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n669 : Good false 150519808 2038431744 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g671 g672
theorem n670 : Good false 147292160 2038431744 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n668 n669
theorem g673 : Good false 144064512 2034237440 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c673 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g674 : Good false 144064512 2042626048 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c674 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n671 : Good false 144064512 2038431744 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g673 g674
theorem g675 : Good false 150519808 2038431744 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c675 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n672 : Good false 147292160 2038431744 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n671 g675
theorem n673 : Good false 147292160 2038431744 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n670 n672
theorem n674 : Good false 147292160 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n667 n673
theorem n675 : Good false 140836864 2030043136 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n661 n674
theorem n676 : Good false 140836864 2030043136 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n648 n675
theorem g676 : Good false 131153920 2051014656 2084569088 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c676 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g677 : Good false 131153920 2051014656 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c677 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n677 : Good false 131153920 2051014656 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g676 g677
theorem g678 : Good false 131153920 2059403264 2084569088 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c678 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g679 : Good false 131153920 2059403264 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c679 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n678 : Good false 131153920 2059403264 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g678 g679
theorem n679 : Good false 131153920 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n677 n678
theorem g680 : Good false 137609216 2051014656 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c680 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g681 : Good false 137609216 2059403264 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c681 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n680 : Good false 137609216 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g680 g681
theorem n681 : Good false 134381568 2055208960 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n679 n680
theorem g682 : Good false 131153920 2051014656 2101346304 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c682 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g683 : Good false 131153920 2051014656 2109734912 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c683 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n682 : Good false 131153920 2051014656 2105540608 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g682 g683
theorem g684 : Good false 131153920 2059403264 2101346304 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c684 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g685 : Good false 131153920 2059403264 2109734912 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c685 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n683 : Good false 131153920 2059403264 2105540608 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g684 g685
theorem n684 : Good false 131153920 2055208960 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n682 n683
theorem g686 : Good false 137609216 2051014656 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c686 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g687 : Good false 137609216 2059403264 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c687 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n685 : Good false 137609216 2055208960 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g686 g687
theorem n686 : Good false 134381568 2055208960 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n684 n685
theorem n687 : Good false 134381568 2055208960 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n681 n686
theorem g688 : Good false 129540096 2067791872 2084569088 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c688 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g689 : Good false 132767744 2067791872 2084569088 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c689 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n688 : Good false 131153920 2067791872 2084569088 3227648 4194304 4194304 :=
  good_split_t false _ _ _ _ _ _ 1613824 (by decide) g688 g689
theorem g690 : Good false 131153920 2067791872 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c690 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n689 : Good false 131153920 2067791872 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) n688 g690
theorem g691 : Good false 129540096 2076180480 2084569088 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c691 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g692 : Good false 132767744 2076180480 2084569088 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c692 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n690 : Good false 131153920 2076180480 2084569088 3227648 4194304 4194304 :=
  good_split_t false _ _ _ _ _ _ 1613824 (by decide) g691 g692
theorem g693 : Good false 129540096 2076180480 2092957696 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c693 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g694 : Good false 132767744 2076180480 2092957696 1613824 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c694 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n691 : Good false 131153920 2076180480 2092957696 3227648 4194304 4194304 :=
  good_split_t false _ _ _ _ _ _ 1613824 (by decide) g693 g694
theorem n692 : Good false 131153920 2076180480 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) n690 n691
theorem n693 : Good false 131153920 2071986176 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n689 n692
theorem g695 : Good false 137609216 2067791872 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c695 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g696 : Good false 137609216 2076180480 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c696 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n694 : Good false 137609216 2071986176 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g695 g696
theorem n695 : Good false 134381568 2071986176 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n693 n694
theorem g697 : Good false 131153920 2067791872 2101346304 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c697 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g698 : Good false 131153920 2067791872 2109734912 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c698 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n696 : Good false 131153920 2067791872 2105540608 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g697 g698
theorem g699 : Good false 131153920 2076180480 2101346304 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c699 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g700 : Good false 131153920 2076180480 2109734912 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c700 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n697 : Good false 131153920 2076180480 2105540608 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g699 g700
theorem n698 : Good false 131153920 2071986176 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n696 n697
theorem g701 : Good false 137609216 2067791872 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c701 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g702 : Good false 137609216 2076180480 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c702 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n699 : Good false 137609216 2071986176 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g701 g702
theorem n700 : Good false 134381568 2071986176 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n698 n699
theorem n701 : Good false 134381568 2071986176 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n695 n700
theorem n702 : Good false 134381568 2063597568 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n687 n701
theorem g703 : Good false 144064512 2051014656 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c703 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g704 : Good false 144064512 2059403264 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c704 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n703 : Good false 144064512 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g703 g704
theorem g705 : Good false 150519808 2051014656 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c705 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g706 : Good false 150519808 2059403264 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c706 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n704 : Good false 150519808 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g705 g706
theorem n705 : Good false 147292160 2055208960 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n703 n704
theorem g707 : Good false 144064512 2051014656 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c707 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g708 : Good false 144064512 2059403264 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c708 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n706 : Good false 144064512 2055208960 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g707 g708
theorem g709 : Good false 150519808 2051014656 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c709 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g710 : Good false 150519808 2059403264 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c710 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n707 : Good false 150519808 2055208960 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g709 g710
theorem n708 : Good false 147292160 2055208960 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n706 n707
theorem n709 : Good false 147292160 2055208960 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n705 n708
theorem g711 : Good false 144064512 2067791872 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c711 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g712 : Good false 144064512 2076180480 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c712 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n710 : Good false 144064512 2071986176 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g711 g712
theorem g713 : Good false 150519808 2067791872 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c713 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g714 : Good false 150519808 2076180480 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c714 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n711 : Good false 150519808 2071986176 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g713 g714
theorem n712 : Good false 147292160 2071986176 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n710 n711
theorem g715 : Good false 144064512 2067791872 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c715 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g716 : Good false 144064512 2076180480 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c716 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n713 : Good false 144064512 2071986176 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g715 g716
theorem g717 : Good false 150519808 2067791872 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c717 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g718 : Good false 150519808 2076180480 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c718 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n714 : Good false 150519808 2071986176 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g717 g718
theorem n715 : Good false 147292160 2071986176 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n713 n714
theorem n716 : Good false 147292160 2071986176 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n712 n715
theorem n717 : Good false 147292160 2063597568 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n709 n716
theorem n718 : Good false 140836864 2063597568 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n702 n717
theorem g719 : Good false 131153920 2051014656 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c719 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g720 : Good false 131153920 2059403264 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c720 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n719 : Good false 131153920 2055208960 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g719 g720
theorem g721 : Good false 137609216 2051014656 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c721 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g722 : Good false 137609216 2059403264 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c722 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n720 : Good false 137609216 2055208960 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g721 g722
theorem n721 : Good false 134381568 2055208960 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n719 n720
theorem g723 : Good false 131153920 2051014656 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c723 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g724 : Good false 131153920 2059403264 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c724 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n722 : Good false 131153920 2055208960 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g723 g724
theorem g725 : Good false 137609216 2051014656 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c725 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g726 : Good false 137609216 2059403264 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c726 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n723 : Good false 137609216 2055208960 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g725 g726
theorem n724 : Good false 134381568 2055208960 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n722 n723
theorem n725 : Good false 134381568 2055208960 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n721 n724
theorem g727 : Good false 131153920 2067791872 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c727 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g728 : Good false 131153920 2076180480 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c728 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n726 : Good false 131153920 2071986176 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g727 g728
theorem g729 : Good false 137609216 2067791872 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c729 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g730 : Good false 137609216 2076180480 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c730 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n727 : Good false 137609216 2071986176 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g729 g730
theorem n728 : Good false 134381568 2071986176 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n726 n727
theorem g731 : Good false 131153920 2067791872 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c731 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g732 : Good false 131153920 2076180480 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c732 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n729 : Good false 131153920 2071986176 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g731 g732
theorem g733 : Good false 137609216 2067791872 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c733 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g734 : Good false 137609216 2076180480 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c734 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n730 : Good false 137609216 2071986176 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g733 g734
theorem n731 : Good false 134381568 2071986176 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n729 n730
theorem n732 : Good false 134381568 2071986176 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n728 n731
theorem n733 : Good false 134381568 2063597568 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n725 n732
theorem g735 : Good false 144064512 2051014656 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c735 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g736 : Good false 144064512 2059403264 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c736 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n734 : Good false 144064512 2055208960 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g735 g736
theorem g737 : Good false 150519808 2051014656 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c737 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g738 : Good false 150519808 2059403264 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c738 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n735 : Good false 150519808 2055208960 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g737 g738
theorem n736 : Good false 147292160 2055208960 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n734 n735
theorem g739 : Good false 144064512 2051014656 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c739 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g740 : Good false 144064512 2059403264 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c740 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n737 : Good false 144064512 2055208960 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g739 g740
theorem g741 : Good false 150519808 2055208960 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c741 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n738 : Good false 147292160 2055208960 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n737 g741
theorem n739 : Good false 147292160 2055208960 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n736 n738
theorem g742 : Good false 144064512 2067791872 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c742 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g743 : Good false 144064512 2076180480 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c743 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n740 : Good false 144064512 2071986176 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g742 g743
theorem g744 : Good false 150519808 2071986176 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c744 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n741 : Good false 147292160 2071986176 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n740 g744
theorem g745 : Good false 144064512 2067791872 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c745 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g746 : Good false 144064512 2076180480 2139095040 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c746 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n742 : Good false 144064512 2071986176 2139095040 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g745 g746
theorem g747 : Good false 150519808 2071986176 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c747 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n743 : Good false 147292160 2071986176 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n742 g747
theorem n744 : Good false 147292160 2071986176 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n741 n743
theorem n745 : Good false 147292160 2063597568 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n739 n744
theorem n746 : Good false 140836864 2063597568 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n733 n745
theorem n747 : Good false 140836864 2063597568 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n718 n746
theorem n748 : Good false 140836864 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n676 n747
theorem g748 : Good false 156975104 2017460224 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c748 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g749 : Good false 156975104 2025848832 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c749 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n749 : Good false 156975104 2021654528 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g748 g749
theorem g750 : Good false 163430400 2021654528 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c750 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n750 : Good false 160202752 2021654528 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n749 g750
theorem g751 : Good false 156975104 2017460224 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c751 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g752 : Good false 156975104 2025848832 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c752 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n751 : Good false 156975104 2021654528 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g751 g752
theorem g753 : Good false 163430400 2021654528 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c753 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n752 : Good false 160202752 2021654528 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n751 g753
theorem n753 : Good false 160202752 2021654528 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n750 n752
theorem g754 : Good false 156975104 2034237440 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c754 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g755 : Good false 156975104 2042626048 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c755 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n754 : Good false 156975104 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g754 g755
theorem g756 : Good false 163430400 2034237440 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c756 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g757 : Good false 163430400 2042626048 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c757 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n755 : Good false 163430400 2038431744 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g756 g757
theorem n756 : Good false 160202752 2038431744 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n754 n755
theorem g758 : Good false 156975104 2034237440 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c758 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g759 : Good false 156975104 2042626048 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c759 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n757 : Good false 156975104 2038431744 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g758 g759
theorem g760 : Good false 163430400 2038431744 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c760 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n758 : Good false 160202752 2038431744 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n757 g760
theorem n759 : Good false 160202752 2038431744 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n756 n758
theorem n760 : Good false 160202752 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n753 n759
theorem g761 : Good false 169885696 2021654528 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c761 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g762 : Good false 176340992 2021654528 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c762 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n761 : Good false 173113344 2021654528 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g761 g762
theorem g763 : Good false 169885696 2021654528 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c763 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g764 : Good false 176340992 2021654528 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c764 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n762 : Good false 173113344 2021654528 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g763 g764
theorem n763 : Good false 173113344 2021654528 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n761 n762
theorem g765 : Good false 169885696 2038431744 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c765 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g766 : Good false 176340992 2038431744 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c766 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n764 : Good false 173113344 2038431744 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g765 g766
theorem g767 : Good false 169885696 2038431744 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c767 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g768 : Good false 176340992 2038431744 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c768 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n765 : Good false 173113344 2038431744 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g767 g768
theorem n766 : Good false 173113344 2038431744 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n764 n765
theorem n767 : Good false 173113344 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n763 n766
theorem n768 : Good false 166658048 2030043136 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n760 n767
theorem g769 : Good false 156975104 2021654528 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c769 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g770 : Good false 163430400 2021654528 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c770 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n769 : Good false 160202752 2021654528 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g769 g770
theorem g771 : Good false 156975104 2021654528 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c771 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g772 : Good false 163430400 2021654528 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c772 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n770 : Good false 160202752 2021654528 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g771 g772
theorem n771 : Good false 160202752 2021654528 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n769 n770
theorem g773 : Good false 156975104 2038431744 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c773 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g774 : Good false 163430400 2038431744 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c774 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n772 : Good false 160202752 2038431744 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g773 g774
theorem g775 : Good false 156975104 2038431744 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c775 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g776 : Good false 163430400 2038431744 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c776 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n773 : Good false 160202752 2038431744 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g775 g776
theorem n774 : Good false 160202752 2038431744 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n772 n773
theorem n775 : Good false 160202752 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n771 n774
theorem g777 : Good false 169885696 2021654528 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c777 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g778 : Good false 176340992 2021654528 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c778 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n776 : Good false 173113344 2021654528 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g777 g778
theorem g779 : Good false 173113344 2021654528 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c779 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n777 : Good false 173113344 2021654528 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n776 g779
theorem g780 : Good false 169885696 2038431744 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c780 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g781 : Good false 176340992 2038431744 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c781 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n778 : Good false 173113344 2038431744 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g780 g781
theorem g782 : Good false 173113344 2038431744 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c782 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n779 : Good false 173113344 2038431744 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n778 g782
theorem n780 : Good false 173113344 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n777 n779
theorem n781 : Good false 166658048 2030043136 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n775 n780
theorem n782 : Good false 166658048 2030043136 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n768 n781
theorem g783 : Good false 156975104 2051014656 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c783 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g784 : Good false 156975104 2059403264 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c784 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n783 : Good false 156975104 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g783 g784
theorem g785 : Good false 163430400 2051014656 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c785 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g786 : Good false 163430400 2059403264 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c786 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n784 : Good false 163430400 2055208960 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g785 g786
theorem n785 : Good false 160202752 2055208960 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n783 n784
theorem g787 : Good false 156975104 2051014656 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c787 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g788 : Good false 156975104 2059403264 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c788 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n786 : Good false 156975104 2055208960 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g787 g788
theorem g789 : Good false 163430400 2055208960 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c789 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n787 : Good false 160202752 2055208960 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n786 g789
theorem n788 : Good false 160202752 2055208960 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n785 n787
theorem g790 : Good false 156975104 2071986176 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c790 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g791 : Good false 163430400 2071986176 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c791 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n789 : Good false 160202752 2071986176 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g790 g791
theorem g792 : Good false 156975104 2071986176 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c792 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g793 : Good false 163430400 2071986176 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c793 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n790 : Good false 160202752 2071986176 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g792 g793
theorem n791 : Good false 160202752 2071986176 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n789 n790
theorem n792 : Good false 160202752 2063597568 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n788 n791
theorem g794 : Good false 169885696 2055208960 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c794 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g795 : Good false 176340992 2055208960 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c795 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n793 : Good false 173113344 2055208960 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g794 g795
theorem g796 : Good false 169885696 2055208960 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c796 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g797 : Good false 176340992 2055208960 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c797 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n794 : Good false 173113344 2055208960 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g796 g797
theorem n795 : Good false 173113344 2055208960 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n793 n794
theorem g798 : Good false 173113344 2071986176 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c798 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n796 : Good false 173113344 2063597568 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n795 g798
theorem n797 : Good false 166658048 2063597568 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n792 n796
theorem g799 : Good false 156975104 2055208960 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c799 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g800 : Good false 163430400 2055208960 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c800 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n798 : Good false 160202752 2055208960 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g799 g800
theorem g801 : Good false 156975104 2055208960 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c801 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g802 : Good false 163430400 2055208960 2139095040 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c802 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n799 : Good false 160202752 2055208960 2139095040 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g801 g802
theorem n800 : Good false 160202752 2055208960 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n798 n799
theorem g803 : Good false 160202752 2071986176 2122317824 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c803 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g804 : Good false 160202752 2071986176 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c804 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n801 : Good false 160202752 2071986176 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g803 g804
theorem n802 : Good false 160202752 2063597568 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n800 n801
theorem g805 : Good false 173113344 2055208960 2122317824 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c805 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g806 : Good false 173113344 2055208960 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c806 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n803 : Good false 173113344 2055208960 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g805 g806
theorem g807 : Good false 173113344 2071986176 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c807 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n804 : Good false 173113344 2063597568 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n803 g807
theorem n805 : Good false 166658048 2063597568 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n802 n804
theorem n806 : Good false 166658048 2063597568 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n797 n805
theorem n807 : Good false 166658048 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n782 n806
theorem n808 : Good false 153747456 2046820352 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n748 n807
theorem n809 : Good false 153747456 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n617 n808
theorem g808 : Good false 131153920 2084569088 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c808 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g809 : Good false 131153920 2092957696 2021654528 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c809 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n810 : Good false 131153920 2088763392 2021654528 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g808 g809
theorem g810 : Good false 137609216 2088763392 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c810 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n811 : Good false 134381568 2088763392 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n810 g810
theorem g811 : Good false 131153920 2084569088 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c811 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g812 : Good false 131153920 2092957696 2038431744 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c812 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n812 : Good false 131153920 2088763392 2038431744 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g811 g812
theorem g813 : Good false 137609216 2088763392 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c813 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n813 : Good false 134381568 2088763392 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n812 g813
theorem n814 : Good false 134381568 2088763392 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n811 n813
theorem g814 : Good false 131153920 2105540608 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c814 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g815 : Good false 137609216 2105540608 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c815 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n815 : Good false 134381568 2105540608 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g814 g815
theorem g816 : Good false 134381568 2105540608 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c816 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n816 : Good false 134381568 2105540608 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g816 n815
theorem n817 : Good false 134381568 2097152000 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n814 n816
theorem g817 : Good false 147292160 2088763392 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c817 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g818 : Good false 147292160 2088763392 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c818 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n818 : Good false 147292160 2088763392 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g817 g818
theorem g819 : Good false 147292160 2105540608 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c819 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n819 : Good false 147292160 2097152000 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n818 g819
theorem n820 : Good false 140836864 2097152000 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n817 n819
theorem g820 : Good false 131153920 2084569088 2051014656 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c820 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g821 : Good false 131153920 2084569088 2059403264 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c821 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n821 : Good false 131153920 2084569088 2055208960 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g820 g821
theorem g822 : Good false 131153920 2092957696 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c822 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n822 : Good false 131153920 2088763392 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n821 g822
theorem g823 : Good false 137609216 2084569088 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c823 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g824 : Good false 137609216 2092957696 2055208960 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c824 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n823 : Good false 137609216 2088763392 2055208960 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g823 g824
theorem n824 : Good false 134381568 2088763392 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n822 n823
theorem g825 : Good false 131153920 2084569088 2067791872 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c825 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g826 : Good false 131153920 2084569088 2076180480 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c826 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n825 : Good false 131153920 2084569088 2071986176 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g825 g826
theorem g827 : Good false 131153920 2092957696 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c827 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n826 : Good false 131153920 2088763392 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n825 g827
theorem g828 : Good false 137609216 2084569088 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c828 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g829 : Good false 137609216 2092957696 2071986176 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c829 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n827 : Good false 137609216 2088763392 2071986176 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g828 g829
theorem n828 : Good false 134381568 2088763392 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n826 n827
theorem n829 : Good false 134381568 2088763392 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n824 n828
theorem g830 : Good false 131153920 2105540608 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c830 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g831 : Good false 137609216 2105540608 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c831 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n830 : Good false 134381568 2105540608 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g830 g831
theorem g832 : Good false 131153920 2105540608 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c832 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g833 : Good false 137609216 2105540608 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c833 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n831 : Good false 134381568 2105540608 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g832 g833
theorem n832 : Good false 134381568 2105540608 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n830 n831
theorem n833 : Good false 134381568 2097152000 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n829 n832
theorem g834 : Good false 147292160 2088763392 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c834 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g835 : Good false 147292160 2088763392 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c835 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n834 : Good false 147292160 2088763392 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g834 g835
theorem g836 : Good false 147292160 2105540608 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c836 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g837 : Good false 147292160 2105540608 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c837 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n835 : Good false 147292160 2105540608 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g836 g837
theorem n836 : Good false 147292160 2097152000 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n834 n835
theorem n837 : Good false 140836864 2097152000 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n833 n836
theorem n838 : Good false 140836864 2097152000 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n820 n837
theorem g838 : Good false 131153920 2122317824 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c838 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g839 : Good false 137609216 2122317824 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c839 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n839 : Good false 134381568 2122317824 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g838 g839
theorem g840 : Good false 134381568 2122317824 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c840 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n840 : Good false 134381568 2122317824 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g840 n839
theorem g841 : Good false 131153920 2139095040 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c841 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g842 : Good false 137609216 2139095040 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c842 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n841 : Good false 134381568 2139095040 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g841 g842
theorem g843 : Good false 134381568 2139095040 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c843 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n842 : Good false 134381568 2139095040 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g843 n841
theorem n843 : Good false 134381568 2130706432 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n840 n842
theorem g844 : Good false 147292160 2122317824 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c844 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g845 : Good false 147292160 2122317824 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c845 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n844 : Good false 147292160 2122317824 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g844 g845
theorem g846 : Good false 147292160 2139095040 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c846 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g847 : Good false 147292160 2139095040 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c847 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n845 : Good false 147292160 2139095040 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g846 g847
theorem n846 : Good false 147292160 2130706432 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n844 n845
theorem n847 : Good false 140836864 2130706432 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n843 n846
theorem g848 : Good false 131153920 2122317824 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c848 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g849 : Good false 137609216 2122317824 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c849 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n848 : Good false 134381568 2122317824 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g848 g849
theorem g850 : Good false 131153920 2122317824 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c850 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g851 : Good false 137609216 2122317824 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c851 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n849 : Good false 134381568 2122317824 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g850 g851
theorem n850 : Good false 134381568 2122317824 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n848 n849
theorem g852 : Good false 131153920 2139095040 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c852 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g853 : Good false 137609216 2139095040 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c853 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n851 : Good false 134381568 2139095040 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g852 g853
theorem g854 : Good false 131153920 2139095040 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c854 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g855 : Good false 137609216 2139095040 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c855 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n852 : Good false 134381568 2139095040 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g854 g855
theorem n853 : Good false 134381568 2139095040 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n851 n852
theorem n854 : Good false 134381568 2130706432 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n850 n853
theorem g856 : Good false 147292160 2122317824 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c856 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g857 : Good false 147292160 2122317824 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c857 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n855 : Good false 147292160 2122317824 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g856 g857
theorem g858 : Good false 147292160 2139095040 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c858 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g859 : Good false 147292160 2139095040 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c859 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n856 : Good false 147292160 2139095040 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g858 g859
theorem n857 : Good false 147292160 2130706432 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n855 n856
theorem n858 : Good false 140836864 2130706432 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n854 n857
theorem n859 : Good false 140836864 2130706432 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n847 n858
theorem n860 : Good false 140836864 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n838 n859
theorem g860 : Good false 160202752 2088763392 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c860 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g861 : Good false 160202752 2105540608 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c861 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n861 : Good false 160202752 2097152000 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g860 g861
theorem g862 : Good false 173113344 2088763392 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c862 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g863 : Good false 173113344 2105540608 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c863 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n862 : Good false 173113344 2097152000 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g862 g863
theorem n863 : Good false 166658048 2097152000 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n861 n862
theorem g864 : Good false 160202752 2088763392 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c864 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g865 : Good false 160202752 2105540608 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c865 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n864 : Good false 160202752 2097152000 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g864 g865
theorem g866 : Good false 173113344 2088763392 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c866 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g867 : Good false 173113344 2105540608 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c867 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n865 : Good false 173113344 2097152000 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g866 g867
theorem n866 : Good false 166658048 2097152000 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n864 n865
theorem n867 : Good false 166658048 2097152000 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n863 n866
theorem g868 : Good false 160202752 2122317824 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c868 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g869 : Good false 160202752 2139095040 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c869 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n868 : Good false 160202752 2130706432 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g868 g869
theorem g870 : Good false 173113344 2122317824 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c870 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g871 : Good false 173113344 2139095040 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c871 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n869 : Good false 173113344 2130706432 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g870 g871
theorem n870 : Good false 166658048 2130706432 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n868 n869
theorem g872 : Good false 160202752 2122317824 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c872 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g873 : Good false 160202752 2139095040 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c873 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n871 : Good false 160202752 2130706432 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g872 g873
theorem g874 : Good false 173113344 2122317824 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c874 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g875 : Good false 173113344 2139095040 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c875 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n872 : Good false 173113344 2130706432 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g874 g875
theorem n873 : Good false 166658048 2130706432 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n871 n872
theorem n874 : Good false 166658048 2130706432 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n870 n873
theorem n875 : Good false 166658048 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n867 n874
theorem n876 : Good false 153747456 2113929216 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n860 n875
theorem g876 : Good false 131153920 2084569088 2084569088 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c876 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g877 : Good false 131153920 2084569088 2092957696 3227648 4194304 4194304 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c877 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n877 : Good false 131153920 2084569088 2088763392 3227648 4194304 8388608 :=
  good_split_y false _ _ _ _ _ _ 4194304 (by decide) g876 g877
theorem g878 : Good false 131153920 2092957696 2088763392 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c878 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n878 : Good false 131153920 2088763392 2088763392 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) n877 g878
theorem g879 : Good false 137609216 2088763392 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c879 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n879 : Good false 134381568 2088763392 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n878 g879
theorem g880 : Good false 131153920 2084569088 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c880 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g881 : Good false 131153920 2092957696 2105540608 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c881 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n880 : Good false 131153920 2088763392 2105540608 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g880 g881
theorem g882 : Good false 137609216 2088763392 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c882 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n881 : Good false 134381568 2088763392 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n880 g882
theorem n882 : Good false 134381568 2088763392 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n879 n881
theorem g883 : Good false 131153920 2105540608 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c883 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g884 : Good false 137609216 2105540608 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c884 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n883 : Good false 134381568 2105540608 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g883 g884
theorem g885 : Good false 131153920 2105540608 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c885 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g886 : Good false 137609216 2105540608 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c886 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n884 : Good false 134381568 2105540608 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g885 g886
theorem n885 : Good false 134381568 2105540608 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n883 n884
theorem n886 : Good false 134381568 2097152000 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n882 n885
theorem g887 : Good false 147292160 2088763392 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c887 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g888 : Good false 147292160 2088763392 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c888 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n887 : Good false 147292160 2088763392 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g887 g888
theorem g889 : Good false 147292160 2105540608 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c889 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g890 : Good false 147292160 2105540608 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c890 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n888 : Good false 147292160 2105540608 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g889 g890
theorem n889 : Good false 147292160 2097152000 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n887 n888
theorem n890 : Good false 140836864 2097152000 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n886 n889
theorem g891 : Good false 131153920 2084569088 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c891 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g892 : Good false 131153920 2092957696 2122317824 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c892 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n891 : Good false 131153920 2088763392 2122317824 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g891 g892
theorem g893 : Good false 137609216 2088763392 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c893 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n892 : Good false 134381568 2088763392 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n891 g893
theorem g894 : Good false 134381568 2088763392 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c894 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n893 : Good false 134381568 2088763392 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n892 g894
theorem g895 : Good false 131153920 2105540608 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c895 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g896 : Good false 137609216 2105540608 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c896 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n894 : Good false 134381568 2105540608 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g895 g896
theorem g897 : Good false 134381568 2105540608 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c897 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n895 : Good false 134381568 2105540608 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n894 g897
theorem n896 : Good false 134381568 2097152000 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n893 n895
theorem g898 : Good false 147292160 2088763392 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c898 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g899 : Good false 147292160 2105540608 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c899 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n897 : Good false 147292160 2097152000 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g898 g899
theorem n898 : Good false 140836864 2097152000 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n896 n897
theorem n899 : Good false 140836864 2097152000 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n890 n898
theorem g900 : Good false 131153920 2122317824 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c900 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g901 : Good false 137609216 2122317824 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c901 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n900 : Good false 134381568 2122317824 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g900 g901
theorem g902 : Good false 131153920 2122317824 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c902 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g903 : Good false 137609216 2122317824 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c903 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n901 : Good false 134381568 2122317824 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g902 g903
theorem n902 : Good false 134381568 2122317824 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n900 n901
theorem g904 : Good false 131153920 2139095040 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c904 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g905 : Good false 137609216 2139095040 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c905 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n903 : Good false 134381568 2139095040 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g904 g905
theorem g906 : Good false 131153920 2139095040 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c906 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g907 : Good false 137609216 2139095040 2105540608 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c907 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n904 : Good false 134381568 2139095040 2105540608 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g906 g907
theorem n905 : Good false 134381568 2139095040 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n903 n904
theorem n906 : Good false 134381568 2130706432 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n902 n905
theorem g908 : Good false 147292160 2122317824 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c908 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g909 : Good false 147292160 2122317824 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c909 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n907 : Good false 147292160 2122317824 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g908 g909
theorem g910 : Good false 147292160 2139095040 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c910 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g911 : Good false 147292160 2139095040 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c911 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n908 : Good false 147292160 2139095040 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g910 g911
theorem n909 : Good false 147292160 2130706432 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n907 n908
theorem n910 : Good false 140836864 2130706432 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n906 n909
theorem g912 : Good false 131153920 2122317824 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c912 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g913 : Good false 137609216 2122317824 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c913 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n911 : Good false 134381568 2122317824 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g912 g913
theorem g914 : Good false 134381568 2122317824 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c914 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n912 : Good false 134381568 2122317824 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n911 g914
theorem g915 : Good false 131153920 2139095040 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c915 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g916 : Good false 137609216 2139095040 2122317824 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c916 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n913 : Good false 134381568 2139095040 2122317824 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g915 g916
theorem g917 : Good false 134381568 2139095040 2139095040 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c917 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n914 : Good false 134381568 2139095040 2130706432 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n913 g917
theorem n915 : Good false 134381568 2130706432 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n912 n914
theorem g918 : Good false 147292160 2122317824 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c918 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g919 : Good false 147292160 2139095040 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c919 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n916 : Good false 147292160 2130706432 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g918 g919
theorem n917 : Good false 140836864 2130706432 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n915 n916
theorem n918 : Good false 140836864 2130706432 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n910 n917
theorem n919 : Good false 140836864 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n899 n918
theorem g920 : Good false 160202752 2088763392 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c920 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g921 : Good false 160202752 2105540608 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c921 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n920 : Good false 160202752 2097152000 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g920 g921
theorem g922 : Good false 173113344 2088763392 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c922 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g923 : Good false 173113344 2105540608 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c923 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n921 : Good false 173113344 2097152000 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g922 g923
theorem n922 : Good false 166658048 2097152000 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n920 n921
theorem g924 : Good false 160202752 2088763392 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c924 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g925 : Good false 160202752 2105540608 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c925 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n923 : Good false 160202752 2097152000 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g924 g925
theorem g926 : Good false 173113344 2088763392 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c926 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g927 : Good false 173113344 2105540608 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c927 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n924 : Good false 173113344 2097152000 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g926 g927
theorem n925 : Good false 166658048 2097152000 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n923 n924
theorem n926 : Good false 166658048 2097152000 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n922 n925
theorem g928 : Good false 160202752 2122317824 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c928 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g929 : Good false 160202752 2139095040 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c929 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n927 : Good false 160202752 2130706432 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g928 g929
theorem g930 : Good false 173113344 2122317824 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c930 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g931 : Good false 173113344 2139095040 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c931 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n928 : Good false 173113344 2130706432 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g930 g931
theorem n929 : Good false 166658048 2130706432 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n927 n928
theorem g932 : Good false 160202752 2122317824 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c932 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g933 : Good false 160202752 2139095040 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c933 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n930 : Good false 160202752 2130706432 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g932 g933
theorem g934 : Good false 173113344 2122317824 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c934 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g935 : Good false 173113344 2139095040 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c935 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n931 : Good false 173113344 2130706432 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g934 g935
theorem n932 : Good false 166658048 2130706432 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n930 n931
theorem n933 : Good false 166658048 2130706432 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n929 n932
theorem n934 : Good false 166658048 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n926 n933
theorem n935 : Good false 153747456 2113929216 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n919 n934
theorem n936 : Good false 153747456 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n876 n935
theorem n937 : Good false 153747456 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n809 n936
theorem g936 : Good false 182796288 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c936 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g937 : Good false 189251584 2021654528 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c937 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n938 : Good false 186023936 2021654528 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g936 g937
theorem g938 : Good false 182796288 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c938 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g939 : Good false 189251584 2021654528 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c939 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n939 : Good false 186023936 2021654528 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g938 g939
theorem n940 : Good false 186023936 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n938 n939
theorem g940 : Good false 182796288 2038431744 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c940 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g941 : Good false 189251584 2038431744 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c941 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n941 : Good false 186023936 2038431744 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g940 g941
theorem g942 : Good false 182796288 2038431744 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c942 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g943 : Good false 189251584 2038431744 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c943 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n942 : Good false 186023936 2038431744 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g942 g943
theorem n943 : Good false 186023936 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n941 n942
theorem n944 : Good false 186023936 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n940 n943
theorem g944 : Good false 198934528 2021654528 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c944 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g945 : Good false 198934528 2021654528 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c945 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n945 : Good false 198934528 2021654528 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g944 g945
theorem g946 : Good false 198934528 2038431744 2021654528 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c946 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g947 : Good false 198934528 2038431744 2038431744 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c947 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n946 : Good false 198934528 2038431744 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g946 g947
theorem n947 : Good false 198934528 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n945 n946
theorem n948 : Good false 192479232 2030043136 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n944 n947
theorem g948 : Good false 182796288 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c948 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g949 : Good false 189251584 2021654528 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c949 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n949 : Good false 186023936 2021654528 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g948 g949
theorem g950 : Good false 182796288 2021654528 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c950 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g951 : Good false 189251584 2021654528 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c951 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n950 : Good false 186023936 2021654528 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g950 g951
theorem n951 : Good false 186023936 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n949 n950
theorem g952 : Good false 182796288 2038431744 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c952 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g953 : Good false 189251584 2038431744 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c953 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n952 : Good false 186023936 2038431744 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g952 g953
theorem g954 : Good false 182796288 2038431744 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c954 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g955 : Good false 189251584 2038431744 2071986176 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c955 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n953 : Good false 186023936 2038431744 2071986176 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g954 g955
theorem n954 : Good false 186023936 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n952 n953
theorem n955 : Good false 186023936 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n951 n954
theorem g956 : Good false 198934528 2021654528 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c956 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g957 : Good false 198934528 2021654528 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c957 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n956 : Good false 198934528 2021654528 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g956 g957
theorem g958 : Good false 198934528 2038431744 2055208960 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c958 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g959 : Good false 198934528 2038431744 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c959 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n957 : Good false 198934528 2038431744 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g958 g959
theorem n958 : Good false 198934528 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n956 n957
theorem n959 : Good false 192479232 2030043136 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n955 n958
theorem n960 : Good false 192479232 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n948 n959
theorem g960 : Good false 182796288 2055208960 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c960 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g961 : Good false 189251584 2055208960 2021654528 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c961 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n961 : Good false 186023936 2055208960 2021654528 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g960 g961
theorem g962 : Good false 182796288 2055208960 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c962 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g963 : Good false 189251584 2055208960 2038431744 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c963 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n962 : Good false 186023936 2055208960 2038431744 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g962 g963
theorem n963 : Good false 186023936 2055208960 2030043136 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n961 n962
theorem g964 : Good false 186023936 2071986176 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c964 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n964 : Good false 186023936 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n963 g964
theorem g965 : Good false 198934528 2055208960 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c965 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g966 : Good false 198934528 2071986176 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c966 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n965 : Good false 198934528 2063597568 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g965 g966
theorem n966 : Good false 192479232 2063597568 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n964 n965
theorem g967 : Good false 182796288 2055208960 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c967 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g968 : Good false 189251584 2055208960 2055208960 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c968 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n967 : Good false 186023936 2055208960 2055208960 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g967 g968
theorem g969 : Good false 186023936 2055208960 2071986176 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c969 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n968 : Good false 186023936 2055208960 2063597568 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n967 g969
theorem g970 : Good false 186023936 2071986176 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c970 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n969 : Good false 186023936 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n968 g970
theorem g971 : Good false 198934528 2055208960 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c971 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g972 : Good false 198934528 2071986176 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c972 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n970 : Good false 198934528 2063597568 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g971 g972
theorem n971 : Good false 192479232 2063597568 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n969 n970
theorem n972 : Good false 192479232 2063597568 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n966 n971
theorem n973 : Good false 192479232 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n960 n972
theorem g973 : Good false 211845120 2021654528 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c973 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g974 : Good false 211845120 2038431744 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c974 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n974 : Good false 211845120 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g973 g974
theorem g975 : Good false 224755712 2021654528 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c975 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g976 : Good false 224755712 2038431744 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c976 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n975 : Good false 224755712 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g975 g976
theorem n976 : Good false 218300416 2030043136 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n974 n975
theorem g977 : Good false 211845120 2021654528 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c977 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g978 : Good false 211845120 2038431744 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c978 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n977 : Good false 211845120 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g977 g978
theorem g979 : Good false 224755712 2021654528 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c979 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g980 : Good false 224755712 2038431744 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c980 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n978 : Good false 224755712 2030043136 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g979 g980
theorem n979 : Good false 218300416 2030043136 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n977 n978
theorem n980 : Good false 218300416 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n976 n979
theorem g981 : Good false 211845120 2063597568 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c981 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g982 : Good false 224755712 2063597568 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c982 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n981 : Good false 218300416 2063597568 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g981 g982
theorem g983 : Good false 211845120 2063597568 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c983 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g984 : Good false 224755712 2063597568 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c984 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n982 : Good false 218300416 2063597568 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g983 g984
theorem n983 : Good false 218300416 2063597568 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n981 n982
theorem n984 : Good false 218300416 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n980 n983
theorem n985 : Good false 205389824 2046820352 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n973 n984
theorem g985 : Good false 186023936 2021654528 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c985 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g986 : Good false 186023936 2021654528 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c986 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n986 : Good false 186023936 2021654528 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g985 g986
theorem g987 : Good false 182796288 2038431744 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c987 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g988 : Good false 189251584 2038431744 2088763392 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c988 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n987 : Good false 186023936 2038431744 2088763392 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g987 g988
theorem g989 : Good false 186023936 2038431744 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c989 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n988 : Good false 186023936 2038431744 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n987 g989
theorem n989 : Good false 186023936 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n986 n988
theorem g990 : Good false 198934528 2021654528 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c990 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g991 : Good false 198934528 2038431744 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c991 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n990 : Good false 198934528 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g990 g991
theorem n991 : Good false 192479232 2030043136 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n989 n990
theorem g992 : Good false 186023936 2021654528 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c992 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g993 : Good false 186023936 2038431744 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c993 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n992 : Good false 186023936 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g992 g993
theorem g994 : Good false 198934528 2021654528 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c994 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g995 : Good false 198934528 2038431744 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c995 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n993 : Good false 198934528 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g994 g995
theorem n994 : Good false 192479232 2030043136 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n992 n993
theorem n995 : Good false 192479232 2030043136 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n991 n994
theorem g996 : Good false 186023936 2055208960 2088763392 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c996 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g997 : Good false 186023936 2055208960 2105540608 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c997 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n996 : Good false 186023936 2055208960 2097152000 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g996 g997
theorem g998 : Good false 186023936 2071986176 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c998 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n997 : Good false 186023936 2063597568 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n996 g998
theorem g999 : Good false 198934528 2063597568 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c999 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n998 : Good false 192479232 2063597568 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n997 g999
theorem g1000 : Good false 186023936 2055208960 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1000 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1001 : Good false 186023936 2071986176 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1001 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n999 : Good false 186023936 2063597568 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1000 g1001
theorem g1002 : Good false 198934528 2063597568 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1002 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1000 : Good false 192479232 2063597568 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n999 g1002
theorem n1001 : Good false 192479232 2063597568 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n998 n1000
theorem n1002 : Good false 192479232 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n995 n1001
theorem g1003 : Good false 211845120 2021654528 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1003 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1004 : Good false 211845120 2038431744 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1004 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1003 : Good false 211845120 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1003 g1004
theorem g1005 : Good false 224755712 2021654528 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1005 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1006 : Good false 224755712 2038431744 2097152000 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1006 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1004 : Good false 224755712 2030043136 2097152000 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1005 g1006
theorem n1005 : Good false 218300416 2030043136 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1003 n1004
theorem g1007 : Good false 211845120 2021654528 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1007 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1008 : Good false 211845120 2038431744 2130706432 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1008 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1006 : Good false 211845120 2030043136 2130706432 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1007 g1008
theorem g1009 : Good false 224755712 2030043136 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1009 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1007 : Good false 218300416 2030043136 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1006 g1009
theorem n1008 : Good false 218300416 2030043136 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1005 n1007
theorem g1010 : Good false 218300416 2063597568 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1010 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1011 : Good false 218300416 2063597568 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1011 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1009 : Good false 218300416 2063597568 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1010 g1011
theorem n1010 : Good false 218300416 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1008 n1009
theorem n1011 : Good false 205389824 2046820352 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1002 n1010
theorem n1012 : Good false 205389824 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n985 n1011
theorem g1012 : Good false 186023936 2088763392 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1012 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1013 : Good false 186023936 2105540608 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1013 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1013 : Good false 186023936 2097152000 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1012 g1013
theorem g1014 : Good false 198934528 2097152000 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1014 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1014 : Good false 192479232 2097152000 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1013 g1014
theorem g1015 : Good false 186023936 2088763392 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1015 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1016 : Good false 186023936 2105540608 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1016 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1015 : Good false 186023936 2097152000 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1015 g1016
theorem g1017 : Good false 198934528 2097152000 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1017 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1016 : Good false 192479232 2097152000 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1015 g1017
theorem n1017 : Good false 192479232 2097152000 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1014 n1016
theorem g1018 : Good false 186023936 2122317824 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1018 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1019 : Good false 186023936 2139095040 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1019 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1018 : Good false 186023936 2130706432 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1018 g1019
theorem g1020 : Good false 198934528 2130706432 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1020 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1019 : Good false 192479232 2130706432 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1018 g1020
theorem g1021 : Good false 186023936 2122317824 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1021 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1022 : Good false 186023936 2139095040 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1022 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1020 : Good false 186023936 2130706432 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1021 g1022
theorem g1023 : Good false 198934528 2130706432 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1023 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1021 : Good false 192479232 2130706432 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1020 g1023
theorem n1022 : Good false 192479232 2130706432 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1019 n1021
theorem n1023 : Good false 192479232 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1017 n1022
theorem g1024 : Good false 211845120 2097152000 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1024 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1025 : Good false 224755712 2097152000 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1025 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1024 : Good false 218300416 2097152000 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1024 g1025
theorem g1026 : Good false 218300416 2097152000 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1026 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1025 : Good false 218300416 2097152000 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1024 g1026
theorem g1027 : Good false 211845120 2130706432 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1027 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1028 : Good false 224755712 2130706432 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1028 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1026 : Good false 218300416 2130706432 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1027 g1028
theorem g1029 : Good false 211845120 2130706432 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1029 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1030 : Good false 224755712 2130706432 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1030 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1027 : Good false 218300416 2130706432 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1029 g1030
theorem n1028 : Good false 218300416 2130706432 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1026 n1027
theorem n1029 : Good false 218300416 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1025 n1028
theorem n1030 : Good false 205389824 2113929216 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1023 n1029
theorem g1031 : Good false 186023936 2097152000 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1031 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1032 : Good false 198934528 2097152000 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1032 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1031 : Good false 192479232 2097152000 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1031 g1032
theorem g1033 : Good false 186023936 2097152000 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1033 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1034 : Good false 198934528 2097152000 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1034 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1032 : Good false 192479232 2097152000 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1033 g1034
theorem n1033 : Good false 192479232 2097152000 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1031 n1032
theorem g1035 : Good false 186023936 2130706432 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1035 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1036 : Good false 198934528 2130706432 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1036 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1034 : Good false 192479232 2130706432 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1035 g1036
theorem g1037 : Good false 186023936 2130706432 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1037 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1038 : Good false 198934528 2130706432 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1038 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1035 : Good false 192479232 2130706432 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1037 g1038
theorem n1036 : Good false 192479232 2130706432 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1034 n1035
theorem n1037 : Good false 192479232 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1033 n1036
theorem g1039 : Good false 218300416 2097152000 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1039 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1040 : Good false 218300416 2097152000 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1040 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1038 : Good false 218300416 2097152000 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1039 g1040
theorem g1041 : Good false 218300416 2130706432 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1041 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1042 : Good false 218300416 2130706432 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1042 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1039 : Good false 218300416 2130706432 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1041 g1042
theorem n1040 : Good false 218300416 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1038 n1039
theorem n1041 : Good false 205389824 2113929216 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1037 n1040
theorem n1042 : Good false 205389824 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1030 n1041
theorem n1043 : Good false 205389824 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1012 n1042
theorem n1044 : Good false 179568640 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n937 n1043
theorem n1045 : Good false 179568640 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n405 n1044
theorem n1046 : Good false 179568640 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n246 n1045
theorem g1043 : Good false 244121600 1912602624 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1043 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1044 : Good false 269942784 1912602624 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1044 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1047 : Good false 257032192 1912602624 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1043 g1044
theorem g1045 : Good false 263487488 1929379840 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1045 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1046 : Good false 276398080 1929379840 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1046 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1048 : Good false 269942784 1929379840 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1045 g1046
theorem g1047 : Good false 269942784 1929379840 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1047 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1049 : Good false 269942784 1929379840 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1047 n1048
theorem g1048 : Good false 269942784 1895825408 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1048 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1050 : Good false 269942784 1912602624 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1048 n1049
theorem g1049 : Good false 244121600 1912602624 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1049 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1051 : Good false 257032192 1912602624 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1049 n1050
theorem n1052 : Good false 257032192 1912602624 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1047 n1051
theorem g1050 : Good false 237666304 1962934272 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1050 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1051 : Good false 250576896 1962934272 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1051 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1053 : Good false 244121600 1962934272 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1050 g1051
theorem g1052 : Good false 244121600 1962934272 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1052 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1054 : Good false 244121600 1962934272 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1052 n1053
theorem g1053 : Good false 237666304 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1053 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1054 : Good false 250576896 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1054 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1055 : Good false 244121600 1996488704 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1053 g1054
theorem g1055 : Good false 244121600 1996488704 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1055 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1056 : Good false 244121600 1996488704 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1055 n1055
theorem n1057 : Good false 244121600 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1054 n1056
theorem g1056 : Good false 263487488 1962934272 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1056 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1057 : Good false 276398080 1962934272 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1057 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1058 : Good false 269942784 1962934272 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1056 g1057
theorem g1058 : Good false 269942784 1962934272 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1058 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1059 : Good false 269942784 1962934272 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1058 n1058
theorem g1059 : Good false 263487488 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1059 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1060 : Good false 276398080 1996488704 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1060 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1060 : Good false 269942784 1996488704 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1059 g1060
theorem g1061 : Good false 269942784 1996488704 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1061 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1061 : Good false 269942784 1996488704 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1061 n1060
theorem n1062 : Good false 269942784 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1059 n1061
theorem n1063 : Good false 257032192 1979711488 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1057 n1062
theorem g1062 : Good false 237666304 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1062 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1063 : Good false 250576896 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1063 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1064 : Good false 244121600 1962934272 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1062 g1063
theorem g1064 : Good false 237666304 1954545664 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1064 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1065 : Good false 237666304 1971322880 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1065 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1065 : Good false 237666304 1962934272 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1064 g1065
theorem g1066 : Good false 250576896 1962934272 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1066 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1066 : Good false 244121600 1962934272 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1065 g1066
theorem n1067 : Good false 244121600 1962934272 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1064 n1066
theorem g1067 : Good false 237666304 1988100096 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1067 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1068 : Good false 237666304 2004877312 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1068 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1068 : Good false 237666304 1996488704 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1067 g1068
theorem g1069 : Good false 250576896 1996488704 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1069 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1069 : Good false 244121600 1996488704 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1068 g1069
theorem g1070 : Good false 237666304 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1070 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1071 : Good false 237666304 2004877312 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1071 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1070 : Good false 237666304 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1070 g1071
theorem g1072 : Good false 250576896 1988100096 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1072 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1073 : Good false 250576896 2004877312 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1073 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1071 : Good false 250576896 1996488704 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1072 g1073
theorem n1072 : Good false 244121600 1996488704 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1070 n1071
theorem n1073 : Good false 244121600 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1069 n1072
theorem n1074 : Good false 244121600 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1067 n1073
theorem g1074 : Good false 263487488 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1074 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1075 : Good false 276398080 1962934272 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1075 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1075 : Good false 269942784 1962934272 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1074 g1075
theorem g1076 : Good false 263487488 1962934272 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1076 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1077 : Good false 276398080 1962934272 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1077 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1076 : Good false 269942784 1962934272 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1076 g1077
theorem n1077 : Good false 269942784 1962934272 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1075 n1076
theorem g1078 : Good false 263487488 1996488704 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1078 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1079 : Good false 276398080 1996488704 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1079 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1078 : Good false 269942784 1996488704 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1078 g1079
theorem g1080 : Good false 263487488 1996488704 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1080 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1081 : Good false 276398080 1996488704 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1081 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1079 : Good false 269942784 1996488704 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1080 g1081
theorem n1080 : Good false 269942784 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1078 n1079
theorem n1081 : Good false 269942784 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1077 n1080
theorem n1082 : Good false 257032192 1979711488 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1074 n1081
theorem n1083 : Good false 257032192 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1063 n1082
theorem n1084 : Good false 257032192 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1052 n1083
theorem g1082 : Good false 295763968 1895825408 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1082 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1083 : Good false 295763968 1929379840 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1083 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1085 : Good false 295763968 1912602624 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1082 g1083
theorem g1084 : Good false 321585152 1895825408 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1084 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1085 : Good false 321585152 1929379840 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1085 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1086 : Good false 321585152 1912602624 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1084 g1085
theorem n1087 : Good false 308674560 1912602624 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1085 n1086
theorem g1086 : Good false 295763968 1929379840 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1086 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1087 : Good false 295763968 1929379840 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1087 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1088 : Good false 295763968 1929379840 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1086 g1087
theorem g1088 : Good false 295763968 1895825408 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1088 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1089 : Good false 295763968 1912602624 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1088 n1088
theorem g1089 : Good false 321585152 1895825408 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1089 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1090 : Good false 321585152 1929379840 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1090 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1090 : Good false 321585152 1912602624 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1089 g1090
theorem n1091 : Good false 308674560 1912602624 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1089 n1090
theorem n1092 : Good false 308674560 1912602624 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1087 n1091
theorem g1091 : Good false 295763968 1962934272 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1091 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1092 : Good false 295763968 1962934272 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1092 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1093 : Good false 295763968 1962934272 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1091 g1092
theorem g1093 : Good false 295763968 1996488704 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1093 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1094 : Good false 295763968 1996488704 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1094 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1094 : Good false 295763968 1996488704 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1093 g1094
theorem n1095 : Good false 295763968 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1093 n1094
theorem g1095 : Good false 321585152 1962934272 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1095 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1096 : Good false 321585152 1996488704 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1096 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1096 : Good false 321585152 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1095 g1096
theorem n1097 : Good false 308674560 1979711488 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1095 n1096
theorem g1097 : Good false 295763968 1962934272 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1097 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1098 : Good false 295763968 1962934272 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1098 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1098 : Good false 295763968 1962934272 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1097 g1098
theorem g1099 : Good false 295763968 1996488704 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1099 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1100 : Good false 295763968 1996488704 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1100 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1099 : Good false 295763968 1996488704 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1099 g1100
theorem n1100 : Good false 295763968 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1098 n1099
theorem g1101 : Good false 321585152 1962934272 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1101 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1102 : Good false 321585152 1996488704 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1102 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1101 : Good false 321585152 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1101 g1102
theorem n1102 : Good false 308674560 1979711488 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1100 n1101
theorem n1103 : Good false 308674560 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1097 n1102
theorem n1104 : Good false 308674560 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1092 n1103
theorem n1105 : Good false 282853376 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1084 n1104
theorem g1103 : Good false 244121600 1929379840 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1103 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1104 : Good false 244121600 1929379840 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1104 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1106 : Good false 244121600 1929379840 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1103 g1104
theorem g1105 : Good false 244121600 1895825408 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1105 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1107 : Good false 244121600 1912602624 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1105 n1106
theorem g1106 : Good false 263487488 1929379840 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1106 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1107 : Good false 276398080 1929379840 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1107 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1108 : Good false 269942784 1929379840 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1106 g1107
theorem g1108 : Good false 269942784 1929379840 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1108 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1109 : Good false 269942784 1929379840 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1108 g1108
theorem g1109 : Good false 269942784 1895825408 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1109 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1110 : Good false 269942784 1912602624 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1109 n1109
theorem n1111 : Good false 257032192 1912602624 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1107 n1110
theorem g1110 : Good false 244121600 1929379840 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1110 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1111 : Good false 244121600 1929379840 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1111 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1112 : Good false 244121600 1929379840 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1110 g1111
theorem g1112 : Good false 244121600 1895825408 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1112 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1113 : Good false 244121600 1912602624 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1112 n1112
theorem g1113 : Good false 269942784 1895825408 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1113 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1114 : Good false 269942784 1929379840 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1114 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1114 : Good false 269942784 1912602624 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1113 g1114
theorem n1115 : Good false 257032192 1912602624 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1113 n1114
theorem n1116 : Good false 257032192 1912602624 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1111 n1115
theorem g1115 : Good false 237666304 1954545664 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1115 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1116 : Good false 237666304 1971322880 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1116 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1117 : Good false 237666304 1962934272 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1115 g1116
theorem g1117 : Good false 250576896 1962934272 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1117 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1118 : Good false 244121600 1962934272 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1117 g1117
theorem g1118 : Good false 237666304 1962934272 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1118 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1119 : Good false 250576896 1962934272 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1119 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1119 : Good false 244121600 1962934272 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1118 g1119
theorem n1120 : Good false 244121600 1962934272 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1118 n1119
theorem g1120 : Good false 237666304 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1120 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1121 : Good false 237666304 2004877312 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1121 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1121 : Good false 237666304 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1120 g1121
theorem g1122 : Good false 250576896 1988100096 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1122 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1123 : Good false 250576896 2004877312 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1123 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1122 : Good false 250576896 1996488704 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1122 g1123
theorem n1123 : Good false 244121600 1996488704 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1121 n1122
theorem g1124 : Good false 237666304 1988100096 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1124 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1125 : Good false 237666304 2004877312 2063597568 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1125 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1124 : Good false 237666304 1996488704 2063597568 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1124 g1125
theorem g1126 : Good false 250576896 1996488704 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1126 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1125 : Good false 244121600 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1124 g1126
theorem n1126 : Good false 244121600 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1123 n1125
theorem n1127 : Good false 244121600 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1120 n1126
theorem g1127 : Good false 263487488 1962934272 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1127 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1128 : Good false 276398080 1962934272 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1128 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1128 : Good false 269942784 1962934272 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1127 g1128
theorem g1129 : Good false 263487488 1962934272 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1129 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1130 : Good false 276398080 1962934272 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1130 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1129 : Good false 269942784 1962934272 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1129 g1130
theorem n1130 : Good false 269942784 1962934272 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1128 n1129
theorem g1131 : Good false 263487488 1996488704 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1131 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1132 : Good false 276398080 1996488704 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1132 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1131 : Good false 269942784 1996488704 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1131 g1132
theorem g1133 : Good false 263487488 1996488704 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1133 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1134 : Good false 276398080 1996488704 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1134 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1132 : Good false 269942784 1996488704 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1133 g1134
theorem n1133 : Good false 269942784 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1131 n1132
theorem n1134 : Good false 269942784 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1130 n1133
theorem n1135 : Good false 257032192 1979711488 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1127 n1134
theorem g1135 : Good false 237666304 1962934272 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1135 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1136 : Good false 250576896 1962934272 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1136 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1136 : Good false 244121600 1962934272 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1135 g1136
theorem g1137 : Good false 244121600 1962934272 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1137 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1137 : Good false 244121600 1962934272 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1136 g1137
theorem g1138 : Good false 237666304 1996488704 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1138 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1139 : Good false 250576896 1996488704 2097152000 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1139 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1138 : Good false 244121600 1996488704 2097152000 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1138 g1139
theorem g1140 : Good false 237666304 1996488704 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1140 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1141 : Good false 250576896 1996488704 2130706432 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1141 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1139 : Good false 244121600 1996488704 2130706432 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1140 g1141
theorem n1140 : Good false 244121600 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1138 n1139
theorem n1141 : Good false 244121600 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1137 n1140
theorem g1142 : Good false 269942784 1962934272 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1142 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1143 : Good false 269942784 1962934272 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1143 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1142 : Good false 269942784 1962934272 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1142 g1143
theorem g1144 : Good false 269942784 1996488704 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1144 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1145 : Good false 269942784 1996488704 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1145 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1143 : Good false 269942784 1996488704 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1144 g1145
theorem n1144 : Good false 269942784 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1142 n1143
theorem n1145 : Good false 257032192 1979711488 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1141 n1144
theorem n1146 : Good false 257032192 1979711488 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1135 n1145
theorem n1147 : Good false 257032192 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1116 n1146
theorem g1146 : Good false 295763968 1895825408 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1146 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1147 : Good false 295763968 1929379840 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1147 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1148 : Good false 295763968 1912602624 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1146 g1147
theorem g1148 : Good false 321585152 1895825408 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1148 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1149 : Good false 321585152 1929379840 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1149 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1149 : Good false 321585152 1912602624 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1148 g1149
theorem n1150 : Good false 308674560 1912602624 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1148 n1149
theorem g1150 : Good false 295763968 1895825408 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1150 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1151 : Good false 295763968 1929379840 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1151 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1151 : Good false 295763968 1912602624 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1150 g1151
theorem g1152 : Good false 321585152 1895825408 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1152 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1153 : Good false 321585152 1929379840 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1153 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1152 : Good false 321585152 1912602624 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1152 g1153
theorem n1153 : Good false 308674560 1912602624 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1151 n1152
theorem n1154 : Good false 308674560 1912602624 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1150 n1153
theorem g1154 : Good false 295763968 1962934272 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1154 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1155 : Good false 295763968 1962934272 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1155 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1155 : Good false 295763968 1962934272 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1154 g1155
theorem g1156 : Good false 295763968 1996488704 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1156 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1157 : Good false 295763968 1996488704 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1157 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1156 : Good false 295763968 1996488704 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1156 g1157
theorem n1157 : Good false 295763968 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1155 n1156
theorem g1158 : Good false 321585152 1962934272 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1158 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1159 : Good false 321585152 1996488704 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1159 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1158 : Good false 321585152 1979711488 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1158 g1159
theorem n1159 : Good false 308674560 1979711488 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1157 n1158
theorem g1160 : Good false 295763968 1962934272 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1160 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1161 : Good false 295763968 1996488704 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1161 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1160 : Good false 295763968 1979711488 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1160 g1161
theorem g1162 : Good false 321585152 1979711488 2113929216 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1162 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1161 : Good false 308674560 1979711488 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1160 g1162
theorem n1162 : Good false 308674560 1979711488 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1159 n1161
theorem n1163 : Good false 308674560 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1154 n1162
theorem n1164 : Good false 282853376 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1147 n1163
theorem n1165 : Good false 282853376 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1105 n1164
theorem g1163 : Good false 237666304 2030043136 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1163 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1164 : Good false 250576896 2030043136 1929379840 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1164 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1166 : Good false 244121600 2030043136 1929379840 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1163 g1164
theorem g1165 : Good false 244121600 2030043136 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1165 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1167 : Good false 244121600 2030043136 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1165 n1166
theorem g1166 : Good false 244121600 2063597568 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1166 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1168 : Good false 244121600 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1167 g1166
theorem g1167 : Good false 269942784 2030043136 1895825408 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1167 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1168 : Good false 269942784 2030043136 1929379840 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1168 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1169 : Good false 269942784 2030043136 1912602624 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1167 g1168
theorem g1169 : Good false 269942784 2063597568 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1169 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1170 : Good false 269942784 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1169 g1169
theorem n1171 : Good false 257032192 2046820352 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1168 n1170
theorem g1170 : Good false 237666304 2021654528 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1170 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1171 : Good false 237666304 2038431744 1962934272 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1171 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1172 : Good false 237666304 2030043136 1962934272 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1170 g1171
theorem g1172 : Good false 250576896 2030043136 1962934272 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1172 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1173 : Good false 244121600 2030043136 1962934272 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1172 g1172
theorem g1173 : Good false 237666304 2021654528 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1173 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1174 : Good false 237666304 2038431744 1996488704 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1174 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1174 : Good false 237666304 2030043136 1996488704 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1173 g1174
theorem g1175 : Good false 250576896 2030043136 1996488704 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1175 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1175 : Good false 244121600 2030043136 1996488704 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1174 g1175
theorem n1176 : Good false 244121600 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1173 n1175
theorem g1176 : Good false 244121600 2063597568 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1176 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1177 : Good false 244121600 2063597568 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1177 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1177 : Good false 244121600 2063597568 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1176 g1177
theorem n1178 : Good false 244121600 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1176 n1177
theorem g1178 : Good false 269942784 2030043136 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1178 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1179 : Good false 269942784 2030043136 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1179 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1179 : Good false 269942784 2030043136 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1178 g1179
theorem g1180 : Good false 269942784 2063597568 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1180 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1180 : Good false 269942784 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1179 g1180
theorem n1181 : Good false 257032192 2046820352 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1178 n1180
theorem n1182 : Good false 257032192 2046820352 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1171 n1181
theorem g1181 : Good false 244121600 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1182 : Good false 244121600 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1182 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1183 : Good false 244121600 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1181 g1182
theorem g1183 : Good false 269942784 2097152000 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1183 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1184 : Good false 269942784 2130706432 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1184 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1184 : Good false 269942784 2113929216 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1183 g1184
theorem n1185 : Good false 257032192 2113929216 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1183 n1184
theorem g1185 : Good false 244121600 2097152000 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1185 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1186 : Good false 244121600 2130706432 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1186 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1186 : Good false 244121600 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1185 g1186
theorem g1187 : Good false 269942784 2097152000 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1187 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1188 : Good false 269942784 2130706432 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1188 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1187 : Good false 269942784 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1187 g1188
theorem n1188 : Good false 257032192 2113929216 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1186 n1187
theorem n1189 : Good false 257032192 2113929216 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1185 n1188
theorem n1190 : Good false 257032192 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1182 n1189
theorem g1189 : Good false 295763968 2030043136 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1189 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1190 : Good false 295763968 2063597568 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1190 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1191 : Good false 295763968 2046820352 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1189 g1190
theorem g1191 : Good false 321585152 2046820352 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1191 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1192 : Good false 308674560 2046820352 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1191 g1191
theorem g1192 : Good false 295763968 2030043136 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1192 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1193 : Good false 295763968 2063597568 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1193 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1193 : Good false 295763968 2046820352 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1192 g1193
theorem g1194 : Good false 321585152 2046820352 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1194 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1194 : Good false 308674560 2046820352 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1193 g1194
theorem n1195 : Good false 308674560 2046820352 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1192 n1194
theorem g1195 : Good false 295763968 2113929216 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1195 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1196 : Good false 321585152 2113929216 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1196 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1196 : Good false 308674560 2113929216 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1195 g1196
theorem g1197 : Good false 295763968 2097152000 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1197 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1198 : Good false 295763968 2130706432 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1198 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1197 : Good false 295763968 2113929216 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1197 g1198
theorem g1199 : Good false 321585152 2113929216 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1199 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1198 : Good false 308674560 2113929216 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1197 g1199
theorem n1199 : Good false 308674560 2113929216 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1196 n1198
theorem n1200 : Good false 308674560 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1195 n1199
theorem n1201 : Good false 282853376 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1190 n1200
theorem g1200 : Good false 237666304 2021654528 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1200 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1201 : Good false 237666304 2038431744 2030043136 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1201 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1202 : Good false 237666304 2030043136 2030043136 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1200 g1201
theorem g1202 : Good false 250576896 2030043136 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1202 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1203 : Good false 244121600 2030043136 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1202 g1202
theorem g1203 : Good false 237666304 2030043136 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1203 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1204 : Good false 250576896 2030043136 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1204 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1204 : Good false 244121600 2030043136 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1203 g1204
theorem n1205 : Good false 244121600 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1203 n1204
theorem g1205 : Good false 244121600 2063597568 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1205 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1206 : Good false 244121600 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1205 g1205
theorem g1206 : Good false 269942784 2030043136 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1206 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1207 : Good false 269942784 2030043136 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1207 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1207 : Good false 269942784 2030043136 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1206 g1207
theorem g1208 : Good false 269942784 2063597568 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1208 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1208 : Good false 269942784 2046820352 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1207 g1208
theorem n1209 : Good false 257032192 2046820352 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1206 n1208
theorem g1209 : Good false 244121600 2030043136 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1209 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1210 : Good false 244121600 2030043136 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1210 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1210 : Good false 244121600 2030043136 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1209 g1210
theorem g1211 : Good false 244121600 2063597568 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1211 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1211 : Good false 244121600 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1210 g1211
theorem g1212 : Good false 269942784 2030043136 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1212 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1213 : Good false 269942784 2063597568 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1213 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1212 : Good false 269942784 2046820352 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1212 g1213
theorem n1213 : Good false 257032192 2046820352 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1211 n1212
theorem n1214 : Good false 257032192 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1209 n1213
theorem g1214 : Good false 244121600 2097152000 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1214 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1215 : Good false 244121600 2130706432 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1215 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1215 : Good false 244121600 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1214 g1215
theorem g1216 : Good false 269942784 2097152000 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1216 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1217 : Good false 269942784 2130706432 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1217 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1216 : Good false 269942784 2113929216 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1216 g1217
theorem n1217 : Good false 257032192 2113929216 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1215 n1216
theorem g1218 : Good false 244121600 2097152000 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1218 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1219 : Good false 244121600 2130706432 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1219 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1218 : Good false 244121600 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1218 g1219
theorem g1220 : Good false 269942784 2113929216 2113929216 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1220 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1219 : Good false 257032192 2113929216 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1218 g1220
theorem n1220 : Good false 257032192 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1217 n1219
theorem n1221 : Good false 257032192 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1214 n1220
theorem g1221 : Good false 295763968 2046820352 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1221 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1222 : Good false 321585152 2046820352 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1222 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1222 : Good false 308674560 2046820352 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1221 g1222
theorem g1223 : Good false 308674560 2046820352 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1223 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1223 : Good false 308674560 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1222 g1223
theorem g1224 : Good false 295763968 2113929216 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1224 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1225 : Good false 321585152 2113929216 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1225 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1224 : Good false 308674560 2113929216 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1224 g1225
theorem g1226 : Good false 308674560 2113929216 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1226 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1225 : Good false 308674560 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1224 g1226
theorem n1226 : Good false 308674560 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1223 n1225
theorem n1227 : Good false 282853376 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1221 n1226
theorem n1228 : Good false 282853376 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1201 n1227
theorem n1229 : Good false 282853376 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1165 n1228
theorem n1230 : Good false 231211008 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1046 n1229
theorem n1231 : Good false 231211008 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n81 n1230
theorem n1232 : Good false 231211008 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n49 n1231
theorem g1227 : Good false 411959296 1845493760 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1227 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1228 : Good false 411959296 1845493760 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1228 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1233 : Good false 411959296 1845493760 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1227 g1228
theorem g1229 : Good false 411959296 1778384896 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1229 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1234 : Good false 411959296 1811939328 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1229 n1233
theorem g1230 : Good false 360316928 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1230 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1235 : Good false 386138112 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1230 n1234
theorem g1231 : Good false 386138112 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1231 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1236 : Good false 386138112 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1231 n1235
theorem g1232 : Good false 386138112 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1232 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1237 : Good false 386138112 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1232 n1236
theorem g1233 : Good false 463601664 1811939328 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1233 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1234 : Good false 515244032 1811939328 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1234 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1238 : Good false 489422848 1811939328 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1233 g1234
theorem g1235 : Good false 463601664 1845493760 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1235 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1236 : Good false 463601664 1845493760 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1236 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1239 : Good false 463601664 1845493760 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1235 g1236
theorem g1237 : Good false 463601664 1778384896 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1237 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1240 : Good false 463601664 1811939328 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1237 n1239
theorem g1238 : Good false 515244032 1778384896 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1238 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1239 : Good false 515244032 1845493760 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1239 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1241 : Good false 515244032 1811939328 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1238 g1239
theorem n1242 : Good false 489422848 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1240 n1241
theorem n1243 : Good false 489422848 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1238 n1242
theorem g1240 : Good false 489422848 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1240 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1244 : Good false 489422848 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1240 n1243
theorem n1245 : Good false 437780480 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1237 n1244
theorem g1241 : Good false 360316928 1845493760 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1241 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1242 : Good false 360316928 1845493760 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1242 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1246 : Good false 360316928 1845493760 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1241 g1242
theorem g1243 : Good false 360316928 1778384896 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1243 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1247 : Good false 360316928 1811939328 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1243 n1246
theorem g1244 : Good false 399048704 1845493760 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1244 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1245 : Good false 424869888 1845493760 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1245 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1248 : Good false 411959296 1845493760 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1244 g1245
theorem g1246 : Good false 411959296 1845493760 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1246 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1249 : Good false 411959296 1845493760 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1248 g1246
theorem g1247 : Good false 411959296 1778384896 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1247 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1250 : Good false 411959296 1811939328 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1247 n1249
theorem n1251 : Good false 386138112 1811939328 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1247 n1250
theorem g1248 : Good false 360316928 1845493760 2046820352 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1248 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1249 : Good false 360316928 1845493760 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1249 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1252 : Good false 360316928 1845493760 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1248 g1249
theorem g1250 : Good false 360316928 1778384896 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1250 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1253 : Good false 360316928 1811939328 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1250 n1252
theorem g1251 : Good false 411959296 1845493760 2046820352 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1251 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1252 : Good false 411959296 1845493760 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1252 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1254 : Good false 411959296 1845493760 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1251 g1252
theorem g1253 : Good false 411959296 1778384896 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1253 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1255 : Good false 411959296 1811939328 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1253 n1254
theorem n1256 : Good false 386138112 1811939328 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1253 n1255
theorem n1257 : Good false 386138112 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1251 n1256
theorem g1254 : Good false 386138112 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1254 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1258 : Good false 386138112 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1254 n1257
theorem g1255 : Good false 463601664 1845493760 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1255 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1256 : Good false 463601664 1845493760 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1256 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1259 : Good false 463601664 1845493760 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1255 g1256
theorem g1257 : Good false 463601664 1778384896 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1257 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1260 : Good false 463601664 1811939328 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1257 n1259
theorem g1258 : Good false 515244032 1778384896 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1258 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1259 : Good false 515244032 1845493760 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1259 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1261 : Good false 515244032 1811939328 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1258 g1259
theorem n1262 : Good false 489422848 1811939328 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1260 n1261
theorem g1260 : Good false 463601664 1778384896 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1260 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1261 : Good false 463601664 1845493760 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1261 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1263 : Good false 463601664 1811939328 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1260 g1261
theorem g1262 : Good false 515244032 1811939328 2080374784 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1262 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1264 : Good false 489422848 1811939328 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1263 g1262
theorem n1265 : Good false 489422848 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1262 n1264
theorem g1263 : Good false 489422848 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1263 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1266 : Good false 489422848 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1263 n1265
theorem n1267 : Good false 437780480 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1258 n1266
theorem n1268 : Good false 437780480 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1245 n1267
theorem g1264 : Good false 411959296 1912602624 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1264 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1265 : Good false 411959296 1979711488 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1265 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1269 : Good false 411959296 1946157056 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1264 g1265
theorem g1266 : Good false 360316928 1946157056 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1266 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1270 : Good false 386138112 1946157056 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1266 n1269
theorem g1267 : Good false 347406336 1912602624 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1267 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1268 : Good false 373227520 1912602624 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1268 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1271 : Good false 360316928 1912602624 1778384896 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1267 g1268
theorem g1269 : Good false 347406336 1895825408 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1269 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1270 : Good false 347406336 1929379840 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1270 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1272 : Good false 347406336 1912602624 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1269 g1270
theorem g1271 : Good false 373227520 1912602624 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1271 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1273 : Good false 360316928 1912602624 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1272 g1271
theorem n1274 : Good false 360316928 1912602624 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1271 n1273
theorem g1272 : Good false 347406336 1979711488 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1272 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1273 : Good false 373227520 1979711488 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1273 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1275 : Good false 360316928 1979711488 1778384896 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1272 g1273
theorem g1274 : Good false 347406336 1962934272 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1274 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1275 : Good false 347406336 1996488704 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1275 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1276 : Good false 347406336 1979711488 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1274 g1275
theorem g1276 : Good false 373227520 1962934272 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1276 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1277 : Good false 373227520 1996488704 1845493760 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1277 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1277 : Good false 373227520 1979711488 1845493760 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1276 g1277
theorem n1278 : Good false 360316928 1979711488 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1276 n1277
theorem n1279 : Good false 360316928 1979711488 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1275 n1278
theorem n1280 : Good false 360316928 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1274 n1279
theorem g1278 : Good false 399048704 1912602624 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1278 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1279 : Good false 424869888 1912602624 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1279 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1281 : Good false 411959296 1912602624 1778384896 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1278 g1279
theorem g1280 : Good false 399048704 1912602624 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1280 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1281 : Good false 424869888 1912602624 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1281 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1282 : Good false 411959296 1912602624 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1280 g1281
theorem n1283 : Good false 411959296 1912602624 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1281 n1282
theorem g1282 : Good false 399048704 1979711488 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1282 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1283 : Good false 424869888 1979711488 1778384896 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1283 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1284 : Good false 411959296 1979711488 1778384896 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1282 g1283
theorem g1284 : Good false 399048704 1979711488 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1284 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1285 : Good false 424869888 1979711488 1845493760 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1285 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1285 : Good false 411959296 1979711488 1845493760 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1284 g1285
theorem n1286 : Good false 411959296 1979711488 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1284 n1285
theorem n1287 : Good false 411959296 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1283 n1286
theorem n1288 : Good false 386138112 1946157056 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1280 n1287
theorem n1289 : Good false 386138112 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1270 n1288
theorem g1286 : Good false 360316928 2046820352 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1286 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1287 : Good false 360316928 2046820352 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1287 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1290 : Good false 360316928 2046820352 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1286 g1287
theorem g1288 : Good false 360316928 2113929216 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1288 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1289 : Good false 360316928 2113929216 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1289 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1291 : Good false 360316928 2113929216 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1288 g1289
theorem n1292 : Good false 360316928 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1290 n1291
theorem g1290 : Good false 411959296 2046820352 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1290 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1291 : Good false 411959296 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1291 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1293 : Good false 411959296 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1290 g1291
theorem n1294 : Good false 386138112 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1292 n1293
theorem g1292 : Good false 386138112 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1292 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1295 : Good false 386138112 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1292 n1294
theorem n1296 : Good false 386138112 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1289 n1295
theorem g1293 : Good false 463601664 1912602624 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1293 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1294 : Good false 463601664 1979711488 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1294 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1297 : Good false 463601664 1946157056 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1293 g1294
theorem g1295 : Good false 515244032 1912602624 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1295 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1296 : Good false 515244032 1979711488 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1296 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1298 : Good false 515244032 1946157056 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1295 g1296
theorem n1299 : Good false 489422848 1946157056 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1297 n1298
theorem g1297 : Good false 463601664 1912602624 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1297 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1298 : Good false 463601664 1912602624 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1298 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1300 : Good false 463601664 1912602624 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1297 g1298
theorem g1299 : Good false 463601664 1979711488 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1299 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1300 : Good false 463601664 1979711488 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1300 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1301 : Good false 463601664 1979711488 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1299 g1300
theorem n1302 : Good false 463601664 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1300 n1301
theorem g1301 : Good false 515244032 1912602624 1778384896 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1301 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1302 : Good false 515244032 1912602624 1845493760 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1302 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1303 : Good false 515244032 1912602624 1811939328 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1301 g1302
theorem g1303 : Good false 515244032 1979711488 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1303 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1304 : Good false 515244032 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1303 g1303
theorem n1305 : Good false 489422848 1946157056 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1302 n1304
theorem n1306 : Good false 489422848 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1299 n1305
theorem g1304 : Good false 463601664 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1304 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1305 : Good false 515244032 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1305 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1307 : Good false 489422848 2080374784 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1304 g1305
theorem g1306 : Good false 463601664 2046820352 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1306 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1307 : Good false 463601664 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1307 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1308 : Good false 463601664 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1306 g1307
theorem g1308 : Good false 515244032 2046820352 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1308 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1309 : Good false 515244032 2113929216 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1309 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1309 : Good false 515244032 2080374784 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1308 g1309
theorem n1310 : Good false 489422848 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1308 n1309
theorem n1311 : Good false 489422848 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1307 n1310
theorem n1312 : Good false 489422848 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1306 n1311
theorem n1313 : Good false 437780480 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1296 n1312
theorem g1310 : Good false 347406336 1895825408 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1310 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1311 : Good false 347406336 1929379840 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1311 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1314 : Good false 347406336 1912602624 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1310 g1311
theorem g1312 : Good false 373227520 1895825408 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1312 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1313 : Good false 373227520 1929379840 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1313 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1315 : Good false 373227520 1912602624 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1312 g1313
theorem n1316 : Good false 360316928 1912602624 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1314 n1315
theorem g1314 : Good false 347406336 1895825408 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1314 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1315 : Good false 347406336 1929379840 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1315 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1317 : Good false 347406336 1912602624 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1314 g1315
theorem g1316 : Good false 373227520 1895825408 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1316 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1317 : Good false 373227520 1929379840 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1317 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1318 : Good false 373227520 1912602624 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1316 g1317
theorem n1319 : Good false 360316928 1912602624 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1317 n1318
theorem n1320 : Good false 360316928 1912602624 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1316 n1319
theorem g1318 : Good false 347406336 1962934272 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1318 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1319 : Good false 347406336 1996488704 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1319 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1321 : Good false 347406336 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1318 g1319
theorem g1320 : Good false 373227520 1962934272 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1320 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1321 : Good false 373227520 1996488704 1912602624 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1321 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1322 : Good false 373227520 1979711488 1912602624 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1320 g1321
theorem n1323 : Good false 360316928 1979711488 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1321 n1322
theorem g1322 : Good false 347406336 1962934272 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1322 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1323 : Good false 347406336 1996488704 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1323 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1324 : Good false 347406336 1979711488 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1322 g1323
theorem g1324 : Good false 373227520 1979711488 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1324 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1325 : Good false 360316928 1979711488 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1324 g1324
theorem n1326 : Good false 360316928 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1323 n1325
theorem n1327 : Good false 360316928 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1320 n1326
theorem g1325 : Good false 399048704 1912602624 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1325 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1326 : Good false 424869888 1912602624 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1326 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1328 : Good false 411959296 1912602624 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1325 g1326
theorem g1327 : Good false 399048704 1912602624 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1327 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1328 : Good false 424869888 1912602624 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1328 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1329 : Good false 411959296 1912602624 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1327 g1328
theorem n1330 : Good false 411959296 1912602624 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1328 n1329
theorem g1329 : Good false 399048704 1979711488 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1329 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1330 : Good false 424869888 1979711488 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1330 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1331 : Good false 411959296 1979711488 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1329 g1330
theorem g1331 : Good false 411959296 1979711488 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1331 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1332 : Good false 411959296 1979711488 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1331 g1331
theorem n1333 : Good false 411959296 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1330 n1332
theorem n1334 : Good false 386138112 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1327 n1333
theorem g1332 : Good false 347406336 1895825408 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1332 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1333 : Good false 347406336 1929379840 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1333 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1335 : Good false 347406336 1912602624 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1332 g1333
theorem g1334 : Good false 373227520 1912602624 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1334 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1336 : Good false 360316928 1912602624 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1335 g1334
theorem g1335 : Good false 347406336 1912602624 2113929216 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1335 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1336 : Good false 373227520 1912602624 2113929216 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1336 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1337 : Good false 360316928 1912602624 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1335 g1336
theorem n1338 : Good false 360316928 1912602624 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1336 n1337
theorem g1337 : Good false 347406336 1979711488 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1337 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1338 : Good false 373227520 1979711488 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1338 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1339 : Good false 360316928 1979711488 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1337 g1338
theorem g1339 : Good false 360316928 1979711488 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1339 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1340 : Good false 360316928 1979711488 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1339 g1339
theorem n1341 : Good false 360316928 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1338 n1340
theorem g1340 : Good false 411959296 1912602624 2046820352 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1340 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1341 : Good false 411959296 1912602624 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1341 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1342 : Good false 411959296 1912602624 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1340 g1341
theorem g1342 : Good false 411959296 1979711488 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1342 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1343 : Good false 411959296 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1342 g1342
theorem n1344 : Good false 386138112 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1341 n1343
theorem n1345 : Good false 386138112 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1334 n1344
theorem g1343 : Good false 360316928 2046820352 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1343 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1344 : Good false 360316928 2046820352 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1344 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1346 : Good false 360316928 2046820352 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1343 g1344
theorem g1345 : Good false 347406336 2113929216 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1345 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1346 : Good false 373227520 2113929216 1912602624 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1346 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1347 : Good false 360316928 2113929216 1912602624 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1345 g1346
theorem g1347 : Good false 360316928 2113929216 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1347 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1348 : Good false 360316928 2113929216 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1347 g1347
theorem n1349 : Good false 360316928 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1346 n1348
theorem g1348 : Good false 411959296 2046820352 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1348 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1349 : Good false 411959296 2113929216 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1349 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1350 : Good false 411959296 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1348 g1349
theorem n1351 : Good false 386138112 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1349 n1350
theorem g1350 : Good false 360316928 2046820352 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1350 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1351 : Good false 360316928 2113929216 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1351 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1352 : Good false 360316928 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1350 g1351
theorem g1352 : Good false 411959296 2046820352 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1352 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1353 : Good false 411959296 2113929216 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1353 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1353 : Good false 411959296 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1352 g1353
theorem n1354 : Good false 386138112 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1352 n1353
theorem n1355 : Good false 386138112 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1351 n1354
theorem n1356 : Good false 386138112 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1345 n1355
theorem g1354 : Good false 463601664 1912602624 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1354 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1355 : Good false 463601664 1912602624 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1355 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1357 : Good false 463601664 1912602624 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1354 g1355
theorem g1356 : Good false 463601664 1979711488 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1356 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1358 : Good false 463601664 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1357 g1356
theorem g1357 : Good false 515244032 1912602624 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1357 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1358 : Good false 515244032 1979711488 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1358 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1359 : Good false 515244032 1946157056 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1357 g1358
theorem n1360 : Good false 489422848 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1358 n1359
theorem g1359 : Good false 463601664 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1359 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1360 : Good false 515244032 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1360 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1361 : Good false 489422848 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1359 g1360
theorem n1362 : Good false 489422848 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1360 n1361
theorem g1361 : Good false 463601664 2046820352 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1361 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1362 : Good false 463601664 2113929216 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1362 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1363 : Good false 463601664 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1361 g1362
theorem g1363 : Good false 515244032 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1363 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1364 : Good false 489422848 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1363 g1363
theorem g1364 : Good false 489422848 2080374784 2080374784 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1364 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1365 : Good false 489422848 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1364 g1364
theorem n1366 : Good false 489422848 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1362 n1365
theorem n1367 : Good false 437780480 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1356 n1366
theorem n1368 : Good false 437780480 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1313 n1367
theorem n1369 : Good false 437780480 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1268 n1368
theorem n1370 : Good false 334495744 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1232 n1369
theorem n1371 : Good false 334495744 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n47 n1370
theorem g1365 : Good false 334495744 1342177280 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1365 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1372 : Good false 334495744 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1365 n1371
def m1373 := Range.of_good n1372
theorem g1366 : Good false 153747456 1107296256 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1366 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1367 : Good false 153747456 1174405120 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1367 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1374 : Good false 153747456 1140850688 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1366 g1367
theorem g1368 : Good false 205389824 1140850688 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1368 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1375 : Good false 179568640 1140850688 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1374 g1368
theorem g1369 : Good false 179568640 1140850688 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1369 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1376 : Good false 179568640 1140850688 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1375 g1369
theorem g1370 : Good false 153747456 1308622848 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1370 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1371 : Good false 153747456 1308622848 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1371 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1377 : Good false 153747456 1308622848 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1370 g1371
theorem g1372 : Good false 153747456 1241513984 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1372 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1378 : Good false 153747456 1275068416 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1372 n1377
theorem g1373 : Good false 205389824 1275068416 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1373 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1379 : Good false 179568640 1275068416 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1378 g1373
theorem g1374 : Good false 179568640 1275068416 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1374 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1380 : Good false 179568640 1275068416 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1379 g1374
theorem n1381 : Good false 179568640 1207959552 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1376 n1380
theorem g1375 : Good false 282853376 1140850688 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1375 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1376 : Good false 282853376 1275068416 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1376 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1382 : Good false 282853376 1207959552 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1375 g1376
theorem n1383 : Good false 231211008 1207959552 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1381 n1382
theorem g1377 : Good false 231211008 1207959552 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1377 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1384 : Good false 231211008 1207959552 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1383 g1377
theorem g1378 : Good false 140836864 1375731712 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1378 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1379 : Good false 166658048 1375731712 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1379 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1385 : Good false 153747456 1375731712 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1378 g1379
theorem g1380 : Good false 153747456 1375731712 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1380 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1386 : Good false 153747456 1375731712 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1380 n1385
theorem g1381 : Good false 140836864 1442840576 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1381 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1382 : Good false 166658048 1442840576 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1382 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1387 : Good false 153747456 1442840576 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1381 g1382
theorem g1383 : Good false 153747456 1442840576 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1383 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1388 : Good false 153747456 1442840576 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1383 n1387
theorem n1389 : Good false 153747456 1409286144 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1386 n1388
theorem g1384 : Good false 205389824 1409286144 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1384 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1390 : Good false 179568640 1409286144 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1389 g1384
theorem g1385 : Good false 179568640 1409286144 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1385 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1391 : Good false 179568640 1409286144 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1390 g1385
theorem g1386 : Good false 140836864 1509949440 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1386 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1387 : Good false 166658048 1509949440 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1387 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1392 : Good false 153747456 1509949440 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1386 g1387
theorem g1388 : Good false 153747456 1509949440 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1388 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1393 : Good false 153747456 1509949440 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1388 n1392
theorem g1389 : Good false 140836864 1577058304 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1389 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1390 : Good false 166658048 1577058304 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1390 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1394 : Good false 153747456 1577058304 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1389 g1390
theorem g1391 : Good false 153747456 1577058304 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1391 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1395 : Good false 153747456 1577058304 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1391 n1394
theorem n1396 : Good false 153747456 1543503872 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1393 n1395
theorem g1392 : Good false 205389824 1543503872 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1392 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1397 : Good false 179568640 1543503872 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1396 g1392
theorem g1393 : Good false 153747456 1543503872 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1393 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1394 : Good false 205389824 1543503872 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1394 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1398 : Good false 179568640 1543503872 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1393 g1394
theorem n1399 : Good false 179568640 1543503872 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1397 n1398
theorem n1400 : Good false 179568640 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1391 n1399
theorem g1395 : Good false 282853376 1543503872 2214592512 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1395 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1396 : Good false 282853376 1543503872 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1396 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1401 : Good false 282853376 1543503872 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1395 g1396
theorem g1397 : Good false 282853376 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1397 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1402 : Good false 282853376 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1397 n1401
theorem n1403 : Good false 231211008 1476395008 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1400 n1402
theorem g1398 : Good false 231211008 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1398 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1404 : Good false 231211008 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1403 g1398
theorem n1405 : Good false 231211008 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1384 n1404
theorem g1399 : Good false 437780480 1476395008 2281701376 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1399 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1400 : Good false 437780480 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1400 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1406 : Good false 437780480 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1399 g1400
theorem g1401 : Good false 437780480 1207959552 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1401 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1407 : Good false 437780480 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g1401 n1406
theorem n1408 : Good false 334495744 1342177280 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1405 n1407
theorem g1402 : Good false 334495744 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1402 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1409 : Good false 334495744 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1408 g1402
theorem g1403 : Good false 140836864 1627389952 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1403 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1404 : Good false 140836864 1660944384 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1404 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1410 : Good false 140836864 1644167168 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1403 g1404
theorem g1405 : Good false 166658048 1644167168 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1405 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1411 : Good false 153747456 1644167168 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1410 g1405
theorem g1406 : Good false 153747456 1644167168 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1406 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1412 : Good false 153747456 1644167168 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1406 n1411
theorem g1407 : Good false 140836864 1694498816 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1407 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1408 : Good false 140836864 1728053248 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1408 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1413 : Good false 140836864 1711276032 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1407 g1408
theorem g1409 : Good false 166658048 1711276032 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1409 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1414 : Good false 153747456 1711276032 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1413 g1409
theorem g1410 : Good false 153747456 1711276032 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1410 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1415 : Good false 153747456 1711276032 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1410 n1414
theorem n1416 : Good false 153747456 1677721600 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1412 n1415
theorem g1411 : Good false 205389824 1677721600 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1411 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1417 : Good false 179568640 1677721600 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1416 g1411
theorem g1412 : Good false 205389824 1644167168 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1412 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1413 : Good false 205389824 1711276032 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1413 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1418 : Good false 205389824 1677721600 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1412 g1413
theorem g1414 : Good false 153747456 1677721600 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1414 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1419 : Good false 179568640 1677721600 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1414 n1418
theorem n1420 : Good false 179568640 1677721600 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1417 n1419
theorem g1415 : Good false 140836864 1761607680 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1415 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1416 : Good false 140836864 1795162112 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1416 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1421 : Good false 140836864 1778384896 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1415 g1416
theorem g1417 : Good false 166658048 1778384896 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1417 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1422 : Good false 153747456 1778384896 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1421 g1417
theorem g1418 : Good false 153747456 1778384896 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1418 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1423 : Good false 153747456 1778384896 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1418 n1422
theorem g1419 : Good false 140836864 1828716544 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1419 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1420 : Good false 140836864 1862270976 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1420 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1424 : Good false 140836864 1845493760 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1419 g1420
theorem g1421 : Good false 166658048 1845493760 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1421 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1425 : Good false 153747456 1845493760 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1424 g1421
theorem g1422 : Good false 153747456 1845493760 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1422 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1426 : Good false 153747456 1845493760 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1422 n1425
theorem n1427 : Good false 153747456 1811939328 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1423 n1426
theorem g1423 : Good false 205389824 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1423 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1428 : Good false 179568640 1811939328 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1427 g1423
theorem g1424 : Good false 153747456 1778384896 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1424 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1425 : Good false 153747456 1845493760 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1425 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1429 : Good false 153747456 1811939328 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1424 g1425
theorem g1426 : Good false 205389824 1778384896 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1426 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1427 : Good false 205389824 1845493760 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1427 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1430 : Good false 205389824 1811939328 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1426 g1427
theorem n1431 : Good false 179568640 1811939328 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1429 n1430
theorem n1432 : Good false 179568640 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1428 n1431
theorem n1433 : Good false 179568640 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1420 n1432
theorem g1428 : Good false 282853376 1677721600 2214592512 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1428 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1429 : Good false 282853376 1677721600 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1429 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1434 : Good false 282853376 1677721600 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1428 g1429
theorem g1430 : Good false 257032192 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1430 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1431 : Good false 308674560 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1431 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1435 : Good false 282853376 1811939328 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1430 g1431
theorem g1432 : Good false 282853376 1811939328 2214592512 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1432 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1436 : Good false 282853376 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1432 n1435
theorem n1437 : Good false 282853376 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1434 n1436
theorem n1438 : Good false 231211008 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1433 n1437
theorem g1433 : Good false 231211008 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1433 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1439 : Good false 231211008 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1438 g1433
theorem g1434 : Good false 140836864 1895825408 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1434 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1435 : Good false 140836864 1929379840 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1435 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1440 : Good false 140836864 1912602624 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1434 g1435
theorem g1436 : Good false 166658048 1912602624 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1436 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1441 : Good false 153747456 1912602624 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1440 g1436
theorem g1437 : Good false 153747456 1912602624 2181038080 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1437 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1442 : Good false 153747456 1912602624 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1437 n1441
theorem g1438 : Good false 147292160 2004877312 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1438 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1439 : Good false 147292160 2004877312 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1439 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1443 : Good false 147292160 2004877312 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1438 g1439
theorem g1440 : Good false 147292160 1988100096 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1440 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1444 : Good false 147292160 1996488704 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1440 n1443
theorem g1441 : Good false 134381568 1996488704 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1441 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1445 : Good false 140836864 1996488704 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1441 n1444
theorem g1442 : Good false 140836864 1996488704 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1442 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1446 : Good false 140836864 1996488704 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1445 g1442
theorem g1443 : Good false 140836864 1962934272 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1443 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1447 : Good false 140836864 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1443 n1446
theorem g1444 : Good false 160202752 2004877312 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1444 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1445 : Good false 160202752 2004877312 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1445 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1448 : Good false 160202752 2004877312 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1444 g1445
theorem g1446 : Good false 160202752 1988100096 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1446 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1449 : Good false 160202752 1996488704 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1446 n1448
theorem g1447 : Good false 173113344 1988100096 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1447 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1448 : Good false 173113344 2004877312 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1448 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1450 : Good false 173113344 1996488704 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1447 g1448
theorem n1451 : Good false 166658048 1996488704 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1449 n1450
theorem g1449 : Good false 160202752 1988100096 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1449 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1450 : Good false 160202752 2004877312 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1450 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1452 : Good false 160202752 1996488704 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1449 g1450
theorem g1451 : Good false 173113344 1988100096 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1451 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1452 : Good false 173113344 2004877312 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1452 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1453 : Good false 173113344 1996488704 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1451 g1452
theorem n1454 : Good false 166658048 1996488704 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1452 n1453
theorem n1455 : Good false 166658048 1996488704 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1451 n1454
theorem g1453 : Good false 166658048 1962934272 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1453 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1456 : Good false 166658048 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1453 n1455
theorem n1457 : Good false 153747456 1979711488 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1447 n1456
theorem g1454 : Good false 140836864 1996488704 2231369728 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1454 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1455 : Good false 140836864 1996488704 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1455 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1458 : Good false 140836864 1996488704 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1454 g1455
theorem g1456 : Good false 140836864 1962934272 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1456 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1459 : Good false 140836864 1979711488 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1456 n1458
theorem g1457 : Good false 160202752 1996488704 2231369728 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1457 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1458 : Good false 173113344 1996488704 2231369728 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1458 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1460 : Good false 166658048 1996488704 2231369728 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1457 g1458
theorem g1459 : Good false 166658048 1996488704 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1459 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1461 : Good false 166658048 1996488704 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1460 g1459
theorem g1460 : Good false 166658048 1962934272 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1460 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1462 : Good false 166658048 1979711488 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1460 n1461
theorem n1463 : Good false 153747456 1979711488 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1459 n1462
theorem n1464 : Good false 153747456 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1457 n1463
theorem n1465 : Good false 153747456 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1442 n1464
theorem g1461 : Good false 186023936 1962934272 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1461 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1462 : Good false 198934528 1962934272 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1462 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1466 : Good false 192479232 1962934272 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1461 g1462
theorem g1463 : Good false 192479232 1962934272 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1463 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1467 : Good false 192479232 1962934272 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1466 g1463
theorem g1464 : Good false 186023936 1988100096 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1464 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1465 : Good false 186023936 2004877312 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1465 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1468 : Good false 186023936 1996488704 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1464 g1465
theorem g1466 : Good false 198934528 1988100096 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1466 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1467 : Good false 198934528 2004877312 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1467 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1469 : Good false 198934528 1996488704 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1466 g1467
theorem n1470 : Good false 192479232 1996488704 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1468 n1469
theorem g1468 : Good false 186023936 1996488704 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1468 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1469 : Good false 198934528 1996488704 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1469 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1471 : Good false 192479232 1996488704 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1468 g1469
theorem n1472 : Good false 192479232 1996488704 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1470 n1471
theorem n1473 : Good false 192479232 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1467 n1472
theorem g1470 : Good false 211845120 1962934272 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1470 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1471 : Good false 224755712 1962934272 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1471 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1474 : Good false 218300416 1962934272 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1470 g1471
theorem g1472 : Good false 218300416 1962934272 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1472 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1475 : Good false 218300416 1962934272 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1474 g1472
theorem g1473 : Good false 211845120 1996488704 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1473 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1474 : Good false 224755712 1996488704 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1474 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1476 : Good false 218300416 1996488704 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1473 g1474
theorem g1475 : Good false 218300416 1996488704 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1475 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1477 : Good false 218300416 1996488704 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1476 g1475
theorem n1478 : Good false 218300416 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1475 n1477
theorem n1479 : Good false 205389824 1979711488 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1473 n1478
theorem g1476 : Good false 192479232 1962934272 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1476 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1477 : Good false 192479232 1996488704 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1477 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1480 : Good false 192479232 1979711488 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1476 g1477
theorem g1478 : Good false 218300416 1962934272 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1478 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1479 : Good false 218300416 1996488704 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1479 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1481 : Good false 218300416 1979711488 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1478 g1479
theorem n1482 : Good false 205389824 1979711488 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1480 n1481
theorem n1483 : Good false 205389824 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1479 n1482
theorem g1480 : Good false 205389824 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1480 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1484 : Good false 205389824 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1480 n1483
theorem n1485 : Good false 179568640 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1465 n1484
theorem g1481 : Good false 140836864 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1481 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1482 : Good false 166658048 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1482 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1486 : Good false 153747456 1979711488 2315255808 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1481 g1482
theorem g1483 : Good false 153747456 1979711488 2382364672 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1483 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1487 : Good false 153747456 1979711488 2348810240 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1486 g1483
theorem g1484 : Good false 153747456 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1484 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1488 : Good false 153747456 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1484 n1487
theorem g1485 : Good false 192479232 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1485 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1486 : Good false 218300416 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1486 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1489 : Good false 205389824 1979711488 2315255808 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1485 g1486
theorem g1487 : Good false 205389824 1979711488 2382364672 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1487 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1490 : Good false 205389824 1979711488 2348810240 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1489 g1487
theorem g1488 : Good false 205389824 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1488 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1491 : Good false 205389824 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1488 n1490
theorem n1492 : Good false 179568640 1946157056 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1488 n1491
theorem n1493 : Good false 179568640 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1485 n1492
theorem g1489 : Good false 131153920 2021654528 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1489 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1490 : Good false 137609216 2021654528 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1490 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1494 : Good false 134381568 2021654528 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1489 g1490
theorem g1491 : Good false 131153920 2021654528 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1491 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1492 : Good false 137609216 2021654528 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1492 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1495 : Good false 134381568 2021654528 2172649472 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1491 g1492
theorem n1496 : Good false 134381568 2021654528 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1494 n1495
theorem g1493 : Good false 131153920 2034237440 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1493 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1494 : Good false 131153920 2042626048 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1494 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1497 : Good false 131153920 2038431744 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1493 g1494
theorem g1495 : Good false 137609216 2034237440 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1495 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1496 : Good false 137609216 2042626048 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1496 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1498 : Good false 137609216 2038431744 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1495 g1496
theorem n1499 : Good false 134381568 2038431744 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n1497 n1498
theorem g1497 : Good false 131153920 2038431744 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1497 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1498 : Good false 137609216 2038431744 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1498 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1500 : Good false 134381568 2038431744 2172649472 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1497 g1498
theorem n1501 : Good false 134381568 2038431744 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1499 n1500
theorem n1502 : Good false 134381568 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1496 n1501
theorem g1499 : Good false 144064512 2021654528 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1499 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1500 : Good false 150519808 2021654528 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1500 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1503 : Good false 147292160 2021654528 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1499 g1500
theorem g1501 : Good false 147292160 2021654528 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1501 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1504 : Good false 147292160 2021654528 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1503 g1501
theorem g1502 : Good false 144064512 2038431744 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1502 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1503 : Good false 150519808 2038431744 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1503 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1505 : Good false 147292160 2038431744 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1502 g1503
theorem g1504 : Good false 147292160 2038431744 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1504 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1506 : Good false 147292160 2038431744 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1505 g1504
theorem n1507 : Good false 147292160 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1504 n1506
theorem n1508 : Good false 140836864 2030043136 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1502 n1507
theorem g1505 : Good false 134381568 2021654528 2189426688 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1505 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1506 : Good false 134381568 2021654528 2206203904 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1506 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1509 : Good false 134381568 2021654528 2197815296 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1505 g1506
theorem g1507 : Good false 131153920 2038431744 2189426688 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1507 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1508 : Good false 137609216 2038431744 2189426688 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1508 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1510 : Good false 134381568 2038431744 2189426688 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1507 g1508
theorem g1509 : Good false 134381568 2038431744 2206203904 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1509 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1511 : Good false 134381568 2038431744 2197815296 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1510 g1509
theorem n1512 : Good false 134381568 2030043136 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1509 n1511
theorem g1510 : Good false 147292160 2021654528 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1510 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1511 : Good false 147292160 2038431744 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1511 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1513 : Good false 147292160 2030043136 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1510 g1511
theorem n1514 : Good false 140836864 2030043136 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1512 n1513
theorem n1515 : Good false 140836864 2030043136 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1508 n1514
theorem g1512 : Good false 131153920 2051014656 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1512 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1513 : Good false 131153920 2059403264 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1513 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1516 : Good false 131153920 2055208960 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1512 g1513
theorem g1514 : Good false 137609216 2051014656 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1514 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1515 : Good false 137609216 2059403264 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1515 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1517 : Good false 137609216 2055208960 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1514 g1515
theorem n1518 : Good false 134381568 2055208960 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n1516 n1517
theorem g1516 : Good false 131153920 2055208960 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1516 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1517 : Good false 137609216 2055208960 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1517 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1519 : Good false 134381568 2055208960 2172649472 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1516 g1517
theorem n1520 : Good false 134381568 2055208960 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1518 n1519
theorem g1518 : Good false 131153920 2067791872 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1518 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1519 : Good false 131153920 2076180480 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1519 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1521 : Good false 131153920 2071986176 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1518 g1519
theorem g1520 : Good false 137609216 2067791872 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1520 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1521 : Good false 137609216 2076180480 2155872256 3227648 4194304 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1521 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1522 : Good false 137609216 2071986176 2155872256 3227648 8388608 8388608 :=
  good_split_x false _ _ _ _ _ _ 4194304 (by decide) g1520 g1521
theorem n1523 : Good false 134381568 2071986176 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) n1521 n1522
theorem g1522 : Good false 131153920 2071986176 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1522 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1523 : Good false 137609216 2071986176 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1523 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1524 : Good false 134381568 2071986176 2172649472 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1522 g1523
theorem n1525 : Good false 134381568 2071986176 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1523 n1524
theorem n1526 : Good false 134381568 2063597568 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1520 n1525
theorem g1524 : Good false 144064512 2055208960 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1524 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1525 : Good false 150519808 2055208960 2155872256 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1525 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1527 : Good false 147292160 2055208960 2155872256 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1524 g1525
theorem g1526 : Good false 144064512 2055208960 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1526 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1527 : Good false 150519808 2055208960 2172649472 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1527 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1528 : Good false 147292160 2055208960 2172649472 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1526 g1527
theorem n1529 : Good false 147292160 2055208960 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1527 n1528
theorem g1528 : Good false 147292160 2071986176 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1528 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1529 : Good false 147292160 2071986176 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1529 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1530 : Good false 147292160 2071986176 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1528 g1529
theorem n1531 : Good false 147292160 2063597568 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1529 n1530
theorem n1532 : Good false 140836864 2063597568 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1526 n1531
theorem g1530 : Good false 131153920 2055208960 2189426688 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1530 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1531 : Good false 137609216 2055208960 2189426688 3227648 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1531 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1533 : Good false 134381568 2055208960 2189426688 6455296 8388608 8388608 :=
  good_split_t false _ _ _ _ _ _ 3227648 (by decide) g1530 g1531
theorem g1532 : Good false 134381568 2055208960 2206203904 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1532 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1534 : Good false 134381568 2055208960 2197815296 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) n1533 g1532
theorem g1533 : Good false 134381568 2071986176 2189426688 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1533 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1534 : Good false 134381568 2071986176 2206203904 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1534 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1535 : Good false 134381568 2071986176 2197815296 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1533 g1534
theorem n1536 : Good false 134381568 2063597568 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1534 n1535
theorem g1535 : Good false 147292160 2055208960 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1535 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1536 : Good false 147292160 2071986176 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1536 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1537 : Good false 147292160 2063597568 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1535 g1536
theorem n1538 : Good false 140836864 2063597568 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1536 n1537
theorem n1539 : Good false 140836864 2063597568 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1532 n1538
theorem n1540 : Good false 140836864 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1515 n1539
theorem g1537 : Good false 160202752 2021654528 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1537 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1538 : Good false 160202752 2021654528 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1538 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1541 : Good false 160202752 2021654528 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1537 g1538
theorem g1539 : Good false 160202752 2038431744 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1539 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1540 : Good false 160202752 2038431744 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1540 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1542 : Good false 160202752 2038431744 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1539 g1540
theorem n1543 : Good false 160202752 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1541 n1542
theorem g1541 : Good false 173113344 2021654528 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1541 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1542 : Good false 173113344 2038431744 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1542 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1544 : Good false 173113344 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1541 g1542
theorem n1545 : Good false 166658048 2030043136 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1543 n1544
theorem g1543 : Good false 160202752 2021654528 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1543 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1544 : Good false 160202752 2038431744 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1544 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1546 : Good false 160202752 2030043136 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1543 g1544
theorem g1545 : Good false 173113344 2021654528 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1545 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1546 : Good false 173113344 2038431744 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1546 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1547 : Good false 173113344 2030043136 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1545 g1546
theorem n1548 : Good false 166658048 2030043136 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1546 n1547
theorem n1549 : Good false 166658048 2030043136 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1545 n1548
theorem g1547 : Good false 160202752 2055208960 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1547 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1548 : Good false 160202752 2055208960 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1548 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1550 : Good false 160202752 2055208960 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1547 g1548
theorem g1549 : Good false 160202752 2071986176 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1549 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1551 : Good false 160202752 2063597568 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1550 g1549
theorem g1550 : Good false 173113344 2055208960 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1550 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1551 : Good false 173113344 2071986176 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1551 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1552 : Good false 173113344 2063597568 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1550 g1551
theorem n1553 : Good false 166658048 2063597568 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1551 n1552
theorem g1552 : Good false 160202752 2055208960 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1552 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1553 : Good false 160202752 2071986176 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1553 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1554 : Good false 160202752 2063597568 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1552 g1553
theorem g1554 : Good false 173113344 2063597568 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1554 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1555 : Good false 166658048 2063597568 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1554 g1554
theorem n1556 : Good false 166658048 2063597568 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1553 n1555
theorem n1557 : Good false 166658048 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1549 n1556
theorem n1558 : Good false 153747456 2046820352 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1540 n1557
theorem g1555 : Good false 134381568 2021654528 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1555 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1556 : Good false 134381568 2038431744 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1556 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1559 : Good false 134381568 2030043136 2231369728 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1555 g1556
theorem g1557 : Good false 147292160 2021654528 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1557 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1558 : Good false 147292160 2038431744 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1558 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1560 : Good false 147292160 2030043136 2231369728 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1557 g1558
theorem n1561 : Good false 140836864 2030043136 2231369728 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1559 n1560
theorem g1559 : Good false 134381568 2030043136 2264924160 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1559 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1560 : Good false 147292160 2030043136 2264924160 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1560 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1562 : Good false 140836864 2030043136 2264924160 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1559 g1560
theorem n1563 : Good false 140836864 2030043136 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1561 n1562
theorem g1561 : Good false 134381568 2055208960 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1561 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1562 : Good false 134381568 2071986176 2231369728 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1562 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1564 : Good false 134381568 2063597568 2231369728 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1561 g1562
theorem g1563 : Good false 147292160 2063597568 2231369728 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1563 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1565 : Good false 140836864 2063597568 2231369728 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1564 g1563
theorem g1564 : Good false 140836864 2063597568 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1564 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1566 : Good false 140836864 2063597568 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1565 g1564
theorem n1567 : Good false 140836864 2046820352 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1563 n1566
theorem g1565 : Good false 160202752 2030043136 2231369728 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1565 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1566 : Good false 173113344 2030043136 2231369728 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1566 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1568 : Good false 166658048 2030043136 2231369728 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1565 g1566
theorem g1567 : Good false 166658048 2030043136 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1567 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1569 : Good false 166658048 2030043136 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1568 g1567
theorem g1568 : Good false 166658048 2063597568 2231369728 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1568 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1569 : Good false 166658048 2063597568 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1569 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1570 : Good false 166658048 2063597568 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1568 g1569
theorem n1571 : Good false 166658048 2046820352 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1569 n1570
theorem n1572 : Good false 153747456 2046820352 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1567 n1571
theorem n1573 : Good false 153747456 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1558 n1572
theorem g1570 : Good false 134381568 2088763392 2155872256 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1570 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1571 : Good false 134381568 2088763392 2172649472 6455296 8388608 8388608 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1571 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1574 : Good false 134381568 2088763392 2164260864 6455296 8388608 16777216 :=
  good_split_y false _ _ _ _ _ _ 8388608 (by decide) g1570 g1571
theorem g1572 : Good false 134381568 2105540608 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1572 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1575 : Good false 134381568 2097152000 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) n1574 g1572
theorem g1573 : Good false 147292160 2088763392 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1573 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1574 : Good false 147292160 2105540608 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1574 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1576 : Good false 147292160 2097152000 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1573 g1574
theorem n1577 : Good false 140836864 2097152000 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1575 n1576
theorem g1575 : Good false 134381568 2088763392 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1575 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1576 : Good false 134381568 2105540608 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1576 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1578 : Good false 134381568 2097152000 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1575 g1576
theorem g1577 : Good false 147292160 2097152000 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1577 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1579 : Good false 140836864 2097152000 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1578 g1577
theorem n1580 : Good false 140836864 2097152000 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1577 n1579
theorem g1578 : Good false 134381568 2122317824 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1578 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1579 : Good false 134381568 2139095040 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1579 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1581 : Good false 134381568 2130706432 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1578 g1579
theorem g1580 : Good false 147292160 2122317824 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1580 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1581 : Good false 147292160 2139095040 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1581 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1582 : Good false 147292160 2130706432 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1580 g1581
theorem n1583 : Good false 140836864 2130706432 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1581 n1582
theorem g1582 : Good false 134381568 2122317824 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1582 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1583 : Good false 134381568 2139095040 2197815296 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1583 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1584 : Good false 134381568 2130706432 2197815296 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1582 g1583
theorem g1584 : Good false 147292160 2130706432 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1584 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1585 : Good false 140836864 2130706432 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1584 g1584
theorem n1586 : Good false 140836864 2130706432 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1583 n1585
theorem n1587 : Good false 140836864 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1580 n1586
theorem g1585 : Good false 160202752 2088763392 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1585 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1586 : Good false 160202752 2105540608 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1586 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1588 : Good false 160202752 2097152000 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1585 g1586
theorem g1587 : Good false 173113344 2097152000 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1587 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1589 : Good false 166658048 2097152000 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1588 g1587
theorem g1588 : Good false 166658048 2097152000 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1588 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1590 : Good false 166658048 2097152000 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1589 g1588
theorem g1589 : Good false 160202752 2130706432 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1589 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1590 : Good false 173113344 2130706432 2164260864 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1590 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1591 : Good false 166658048 2130706432 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1589 g1590
theorem g1591 : Good false 166658048 2130706432 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1591 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1592 : Good false 166658048 2130706432 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1591 g1591
theorem n1593 : Good false 166658048 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1590 n1592
theorem n1594 : Good false 153747456 2113929216 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1587 n1593
theorem g1592 : Good false 140836864 2097152000 2231369728 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1592 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1593 : Good false 140836864 2097152000 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1593 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1595 : Good false 140836864 2097152000 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1592 g1593
theorem g1594 : Good false 140836864 2130706432 2231369728 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1594 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1595 : Good false 140836864 2130706432 2264924160 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1595 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1596 : Good false 140836864 2130706432 2248146944 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1594 g1595
theorem n1597 : Good false 140836864 2113929216 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1595 n1596
theorem g1596 : Good false 166658048 2097152000 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1596 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1597 : Good false 166658048 2130706432 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1597 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1598 : Good false 166658048 2113929216 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1596 g1597
theorem n1599 : Good false 153747456 2113929216 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1597 n1598
theorem n1600 : Good false 153747456 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1594 n1599
theorem n1601 : Good false 153747456 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1573 n1600
theorem g1598 : Good false 186023936 2021654528 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1598 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1599 : Good false 186023936 2038431744 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1599 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1602 : Good false 186023936 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1598 g1599
theorem g1600 : Good false 198934528 2021654528 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1600 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1601 : Good false 198934528 2038431744 2164260864 6455296 8388608 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1601 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1603 : Good false 198934528 2030043136 2164260864 6455296 16777216 16777216 :=
  good_split_x false _ _ _ _ _ _ 8388608 (by decide) g1600 g1601
theorem n1604 : Good false 192479232 2030043136 2164260864 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) n1602 n1603
theorem g1602 : Good false 186023936 2030043136 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1602 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1603 : Good false 198934528 2030043136 2197815296 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1603 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1605 : Good false 192479232 2030043136 2197815296 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1602 g1603
theorem n1606 : Good false 192479232 2030043136 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1604 n1605
theorem g1604 : Good false 192479232 2063597568 2164260864 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1604 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1605 : Good false 192479232 2063597568 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1605 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1607 : Good false 192479232 2063597568 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1604 g1605
theorem n1608 : Good false 192479232 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1606 n1607
theorem g1606 : Good false 218300416 2030043136 2164260864 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1606 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1607 : Good false 218300416 2030043136 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1607 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1609 : Good false 218300416 2030043136 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1606 g1607
theorem g1608 : Good false 218300416 2063597568 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1608 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1610 : Good false 218300416 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1609 g1608
theorem n1611 : Good false 205389824 2046820352 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1608 n1610
theorem g1609 : Good false 192479232 2030043136 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1609 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1610 : Good false 192479232 2063597568 2248146944 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1610 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1612 : Good false 192479232 2046820352 2248146944 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1609 g1610
theorem g1611 : Good false 218300416 2046820352 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1611 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1613 : Good false 205389824 2046820352 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1612 g1611
theorem n1614 : Good false 205389824 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1611 n1613
theorem g1612 : Good false 192479232 2097152000 2164260864 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1612 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1613 : Good false 192479232 2097152000 2197815296 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1613 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1615 : Good false 192479232 2097152000 2181038080 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1612 g1613
theorem g1614 : Good false 192479232 2130706432 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1614 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1616 : Good false 192479232 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1615 g1614
theorem g1615 : Good false 218300416 2097152000 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1615 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1616 : Good false 218300416 2130706432 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1616 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1617 : Good false 218300416 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1615 g1616
theorem n1618 : Good false 205389824 2113929216 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1616 n1617
theorem g1617 : Good false 192479232 2113929216 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1617 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1618 : Good false 218300416 2113929216 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1618 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1619 : Good false 205389824 2113929216 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1617 g1618
theorem n1620 : Good false 205389824 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1618 n1619
theorem n1621 : Good false 205389824 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1614 n1620
theorem n1622 : Good false 179568640 2080374784 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1601 n1621
theorem g1619 : Good false 140836864 2030043136 2315255808 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1619 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1620 : Good false 140836864 2063597568 2315255808 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1620 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1623 : Good false 140836864 2046820352 2315255808 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1619 g1620
theorem g1621 : Good false 166658048 2046820352 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1621 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1624 : Good false 153747456 2046820352 2315255808 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1623 g1621
theorem g1622 : Good false 153747456 2046820352 2382364672 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1622 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1625 : Good false 153747456 2046820352 2348810240 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1624 g1622
theorem g1623 : Good false 140836864 2113929216 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1623 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1624 : Good false 166658048 2113929216 2315255808 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1624 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1626 : Good false 153747456 2113929216 2315255808 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1623 g1624
theorem g1625 : Good false 153747456 2113929216 2382364672 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1625 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1627 : Good false 153747456 2113929216 2348810240 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1626 g1625
theorem n1628 : Good false 153747456 2080374784 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1625 n1627
theorem g1626 : Good false 205389824 2046820352 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1626 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1627 : Good false 205389824 2113929216 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1627 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1629 : Good false 205389824 2080374784 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1626 g1627
theorem n1630 : Good false 179568640 2080374784 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1628 n1629
theorem n1631 : Good false 179568640 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1622 n1630
theorem n1632 : Good false 179568640 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1493 n1631
theorem g1628 : Good false 244121600 1912602624 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1628 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1629 : Good false 269942784 1912602624 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1629 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1633 : Good false 257032192 1912602624 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1628 g1629
theorem g1630 : Good false 257032192 1912602624 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1630 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1634 : Good false 257032192 1912602624 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1633 g1630
theorem g1631 : Good false 244121600 1962934272 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1631 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1632 : Good false 244121600 1996488704 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1632 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1635 : Good false 244121600 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1631 g1632
theorem g1633 : Good false 269942784 1962934272 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1633 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1634 : Good false 269942784 1996488704 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1634 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1636 : Good false 269942784 1979711488 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1633 g1634
theorem n1637 : Good false 257032192 1979711488 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1635 n1636
theorem g1635 : Good false 244121600 1979711488 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1635 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1636 : Good false 269942784 1979711488 2248146944 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1636 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1638 : Good false 257032192 1979711488 2248146944 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1635 g1636
theorem n1639 : Good false 257032192 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1637 n1638
theorem n1640 : Good false 257032192 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1634 n1639
theorem g1637 : Good false 295763968 1912602624 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1637 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1638 : Good false 321585152 1912602624 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1638 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1641 : Good false 308674560 1912602624 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1637 g1638
theorem g1639 : Good false 308674560 1912602624 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1639 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1642 : Good false 308674560 1912602624 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1641 g1639
theorem g1640 : Good false 295763968 1979711488 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1640 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1641 : Good false 321585152 1979711488 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1641 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1643 : Good false 308674560 1979711488 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1640 g1641
theorem g1642 : Good false 308674560 1979711488 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1642 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1644 : Good false 308674560 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1643 g1642
theorem n1645 : Good false 308674560 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1642 n1644
theorem n1646 : Good false 282853376 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1640 n1645
theorem g1643 : Good false 257032192 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1643 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1644 : Good false 257032192 1979711488 2348810240 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1644 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1647 : Good false 257032192 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1643 g1644
theorem g1645 : Good false 308674560 1946157056 2348810240 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1645 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1648 : Good false 282853376 1946157056 2348810240 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1647 g1645
theorem n1649 : Good false 282853376 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1646 n1648
theorem g1646 : Good false 244121600 2046820352 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1646 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1647 : Good false 269942784 2046820352 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1647 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1650 : Good false 257032192 2046820352 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1646 g1647
theorem g1648 : Good false 257032192 2046820352 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1648 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1651 : Good false 257032192 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1650 g1648
theorem g1649 : Good false 244121600 2113929216 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1649 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1650 : Good false 269942784 2113929216 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1650 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1652 : Good false 257032192 2113929216 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) g1649 g1650
theorem g1651 : Good false 257032192 2113929216 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1651 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1653 : Good false 257032192 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1652 g1651
theorem n1654 : Good false 257032192 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1651 n1653
theorem g1652 : Good false 308674560 2046820352 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1652 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1653 : Good false 308674560 2113929216 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1653 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1655 : Good false 308674560 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1652 g1653
theorem n1656 : Good false 282853376 2080374784 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1654 n1655
theorem g1654 : Good false 282853376 2080374784 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1654 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1657 : Good false 282853376 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1656 g1654
theorem n1658 : Good false 282853376 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1649 n1657
theorem n1659 : Good false 231211008 2013265920 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1632 n1658
theorem g1655 : Good false 153747456 2080374784 2483027968 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1655 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1656 : Good false 205389824 2080374784 2483027968 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1656 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1660 : Good false 179568640 2080374784 2483027968 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1655 g1656
theorem g1657 : Good false 179568640 2080374784 2617245696 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1657 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1661 : Good false 179568640 2080374784 2550136832 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1660 g1657
theorem g1658 : Good false 179568640 1946157056 2550136832 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1658 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1662 : Good false 179568640 2013265920 2550136832 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1658 n1661
theorem g1659 : Good false 282853376 2013265920 2550136832 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1659 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1663 : Good false 231211008 2013265920 2550136832 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1662 g1659
theorem n1664 : Good false 231211008 2013265920 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1659 n1663
theorem n1665 : Good false 231211008 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1439 n1664
theorem g1660 : Good false 360316928 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1660 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1661 : Good false 411959296 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1661 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1666 : Good false 386138112 1811939328 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1660 g1661
theorem g1662 : Good false 386138112 1811939328 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1662 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1667 : Good false 386138112 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1666 g1662
theorem g1663 : Good false 386138112 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1663 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1668 : Good false 386138112 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1663 n1667
theorem g1664 : Good false 489422848 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1664 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1665 : Good false 489422848 1811939328 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1665 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1669 : Good false 489422848 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1664 g1665
theorem n1670 : Good false 437780480 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1668 n1669
theorem g1666 : Good false 437780480 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1666 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1671 : Good false 437780480 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1670 g1666
theorem g1667 : Good false 360316928 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1667 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1668 : Good false 360316928 1979711488 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1668 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1672 : Good false 360316928 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1667 g1668
theorem g1669 : Good false 411959296 1946157056 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1669 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1673 : Good false 386138112 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1672 g1669
theorem g1670 : Good false 386138112 1946157056 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1670 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1674 : Good false 386138112 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1673 g1670
theorem g1671 : Good false 386138112 2080374784 2214592512 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1671 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1672 : Good false 386138112 2080374784 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1672 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1675 : Good false 386138112 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1671 g1672
theorem n1676 : Good false 386138112 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1674 n1675
theorem g1673 : Good false 489422848 2013265920 2281701376 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1673 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1677 : Good false 437780480 2013265920 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1676 g1673
theorem g1674 : Good false 437780480 2013265920 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1674 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1678 : Good false 437780480 2013265920 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1677 g1674
theorem n1679 : Good false 437780480 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1671 n1678
theorem n1680 : Good false 334495744 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1665 n1679
theorem g1675 : Good false 334495744 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1675 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1681 : Good false 334495744 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1680 g1675
theorem n1682 : Good false 334495744 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n1409 n1681
def m1683 := Range.of_good n1682
theorem g1676 : Good false 334495744 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1676 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1684 := Range.of_good g1676
theorem g1677 : Good false 334495744 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1677 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1685 := Range.of_good g1677
theorem g1678 : Good false 334495744 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1678 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1686 := Range.of_good g1678
def m1687 := Range.merge_y m40 m41
def m1688 := Range.merge_y m1687 m42
def m1689 := Range.merge_y m1688 m43
def m1690 := Range.merge_y m1689 m1373
def m1691 := Range.merge_y m1690 m1683
def m1692 := Range.merge_y m1691 m1684
def m1693 := Range.merge_y m1692 m1685
def m1694 := Range.merge_y m1693 m1686
theorem g1679 : Good false 334495744 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1679 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1695 := Range.of_good g1679
theorem g1680 : Good false 334495744 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1680 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1696 := Range.of_good g1680
theorem g1681 : Good false 334495744 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1681 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1697 := Range.of_good g1681
theorem g1682 : Good false 334495744 2684354560 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1682 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1698 := Range.of_good g1682
theorem g1683 : Good false 257032192 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1683 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1684 : Good false 308674560 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1684 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1699 : Good false 282853376 2214592512 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1683 g1684
theorem g1685 : Good false 282853376 2214592512 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1685 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1700 : Good false 282853376 2214592512 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1685 n1699
theorem g1686 : Good false 282853376 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1686 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1701 : Good false 282853376 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1700 g1686
theorem g1687 : Good false 179568640 2281701376 1744830464 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1687 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1702 : Good false 231211008 2281701376 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1687 n1701
theorem g1688 : Good false 140836864 2164260864 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1688 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1689 : Good false 140836864 2164260864 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1689 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1703 : Good false 140836864 2164260864 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1688 g1689
theorem g1690 : Good false 140836864 2197815296 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1690 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1704 : Good false 140836864 2181038080 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1703 g1690
theorem g1691 : Good false 166658048 2164260864 1962934272 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1691 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1692 : Good false 166658048 2164260864 1996488704 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1692 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1705 : Good false 166658048 2164260864 1979711488 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1691 g1692
theorem g1693 : Good false 166658048 2197815296 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1693 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1706 : Good false 166658048 2181038080 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1705 g1693
theorem n1707 : Good false 153747456 2181038080 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1704 n1706
theorem g1694 : Good false 153747456 2181038080 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1694 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1708 : Good false 153747456 2181038080 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1694 n1707
theorem g1695 : Good false 153747456 2248146944 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1695 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1709 : Good false 153747456 2214592512 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1708 g1695
theorem g1696 : Good false 192479232 2164260864 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1696 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1697 : Good false 192479232 2197815296 1979711488 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1697 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1710 : Good false 192479232 2181038080 1979711488 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1696 g1697
theorem g1698 : Good false 218300416 2181038080 1979711488 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1698 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1711 : Good false 205389824 2181038080 1979711488 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1710 g1698
theorem g1699 : Good false 205389824 2181038080 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1699 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1712 : Good false 205389824 2181038080 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1699 n1711
theorem g1700 : Good false 205389824 2248146944 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1700 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1713 : Good false 205389824 2214592512 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1712 g1700
theorem n1714 : Good false 179568640 2214592512 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1709 n1713
theorem g1701 : Good false 134381568 2164260864 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1701 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1702 : Good false 147292160 2164260864 2030043136 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1702 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1715 : Good false 140836864 2164260864 2030043136 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1701 g1702
theorem g1703 : Good false 134381568 2164260864 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1703 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1704 : Good false 147292160 2164260864 2063597568 6455296 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1704 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1716 : Good false 140836864 2164260864 2063597568 12910592 16777216 16777216 :=
  good_split_t false _ _ _ _ _ _ 6455296 (by decide) g1703 g1704
theorem n1717 : Good false 140836864 2164260864 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) n1715 n1716
theorem g1705 : Good false 140836864 2197815296 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1705 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1718 : Good false 140836864 2181038080 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1717 g1705
theorem g1706 : Good false 166658048 2164260864 2030043136 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1706 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1707 : Good false 166658048 2164260864 2063597568 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1707 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1719 : Good false 166658048 2164260864 2046820352 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1706 g1707
theorem g1708 : Good false 166658048 2197815296 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1708 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1720 : Good false 166658048 2181038080 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1719 g1708
theorem n1721 : Good false 153747456 2181038080 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1718 n1720
theorem g1709 : Good false 140836864 2164260864 2097152000 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1709 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1710 : Good false 140836864 2164260864 2130706432 12910592 16777216 16777216 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1710 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1722 : Good false 140836864 2164260864 2113929216 12910592 16777216 33554432 :=
  good_split_y false _ _ _ _ _ _ 16777216 (by decide) g1709 g1710
theorem g1711 : Good false 140836864 2197815296 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1711 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1723 : Good false 140836864 2181038080 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) n1722 g1711
theorem g1712 : Good false 166658048 2164260864 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1712 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1713 : Good false 166658048 2197815296 2113929216 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1713 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1724 : Good false 166658048 2181038080 2113929216 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1712 g1713
theorem n1725 : Good false 153747456 2181038080 2113929216 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1723 n1724
theorem n1726 : Good false 153747456 2181038080 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1721 n1725
theorem g1714 : Good false 153747456 2248146944 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1714 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1727 : Good false 153747456 2214592512 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1726 g1714
theorem g1715 : Good false 192479232 2164260864 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1715 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1716 : Good false 192479232 2197815296 2046820352 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1716 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1728 : Good false 192479232 2181038080 2046820352 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1715 g1716
theorem g1717 : Good false 218300416 2181038080 2046820352 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1717 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1729 : Good false 205389824 2181038080 2046820352 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1728 g1717
theorem g1718 : Good false 205389824 2181038080 2113929216 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1718 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1730 : Good false 205389824 2181038080 2080374784 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1729 g1718
theorem g1719 : Good false 205389824 2248146944 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1719 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1731 : Good false 205389824 2214592512 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1730 g1719
theorem n1732 : Good false 179568640 2214592512 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1727 n1731
theorem n1733 : Good false 179568640 2214592512 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1714 n1732
theorem g1720 : Good false 179568640 2348810240 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1720 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1734 : Good false 179568640 2281701376 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1733 g1720
theorem g1721 : Good false 257032192 2181038080 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1721 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1722 : Good false 257032192 2181038080 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1722 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1735 : Good false 257032192 2181038080 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1721 g1722
theorem g1723 : Good false 257032192 2248146944 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1723 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1736 : Good false 257032192 2214592512 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1735 g1723
theorem g1724 : Good false 308674560 2181038080 1912602624 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1724 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1725 : Good false 308674560 2181038080 1979711488 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1725 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1737 : Good false 308674560 2181038080 1946157056 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) g1724 g1725
theorem g1726 : Good false 308674560 2248146944 1946157056 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1726 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1738 : Good false 308674560 2214592512 1946157056 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1737 g1726
theorem n1739 : Good false 282853376 2214592512 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1736 n1738
theorem g1727 : Good false 257032192 2181038080 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1727 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1728 : Good false 257032192 2248146944 2080374784 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1728 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1740 : Good false 257032192 2214592512 2080374784 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1727 g1728
theorem g1729 : Good false 308674560 2214592512 2080374784 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1729 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1741 : Good false 282853376 2214592512 2080374784 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1740 g1729
theorem n1742 : Good false 282853376 2214592512 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1739 n1741
theorem g1730 : Good false 282853376 2348810240 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1730 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1743 : Good false 282853376 2281701376 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1742 g1730
theorem n1744 : Good false 231211008 2281701376 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1734 n1743
theorem n1745 : Good false 231211008 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1702 n1744
theorem g1731 : Good false 231211008 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1731 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1746 : Good false 231211008 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1745 g1731
theorem g1732 : Good false 360316928 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1732 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1733 : Good false 411959296 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1733 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1747 : Good false 386138112 2214592512 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1732 g1733
theorem g1734 : Good false 386138112 2214592512 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1734 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1748 : Good false 386138112 2214592512 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1734 n1747
theorem g1735 : Good false 386138112 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1735 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1749 : Good false 386138112 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1748 g1735
theorem g1736 : Good false 463601664 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1736 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1737 : Good false 515244032 2214592512 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1737 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1750 : Good false 489422848 2214592512 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1736 g1737
theorem g1738 : Good false 489422848 2214592512 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1738 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1751 : Good false 489422848 2214592512 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1738 n1750
theorem g1739 : Good false 489422848 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1739 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1752 : Good false 489422848 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1751 g1739
theorem n1753 : Good false 437780480 2281701376 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1749 n1752
theorem g1740 : Good false 360316928 2214592512 1946157056 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1740 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1741 : Good false 411959296 2214592512 1946157056 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1741 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1754 : Good false 386138112 2214592512 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1740 g1741
theorem g1742 : Good false 386138112 2214592512 2080374784 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1742 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1755 : Good false 386138112 2214592512 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1754 g1742
theorem g1743 : Good false 386138112 2348810240 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1743 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1756 : Good false 386138112 2281701376 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1755 g1743
theorem g1744 : Good false 489422848 2214592512 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1744 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1745 : Good false 489422848 2348810240 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1745 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1757 : Good false 489422848 2281701376 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1744 g1745
theorem n1758 : Good false 437780480 2281701376 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1756 n1757
theorem n1759 : Good false 437780480 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1753 n1758
theorem g1746 : Good false 437780480 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1746 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1760 : Good false 437780480 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1759 g1746
theorem n1761 : Good false 334495744 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1746 n1760
theorem g1747 : Good false 334495744 2415919104 1342177280 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1747 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1762 : Good false 334495744 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g1747 n1761
theorem g1748 : Good false 334495744 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1748 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1763 : Good false 334495744 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n1762 g1748
def m1764 := Range.of_good n1763
theorem g1749 : Good false 140836864 2164260864 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1749 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1750 : Good false 140836864 2197815296 2181038080 12910592 16777216 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1750 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1765 : Good false 140836864 2181038080 2181038080 12910592 33554432 33554432 :=
  good_split_x false _ _ _ _ _ _ 16777216 (by decide) g1749 g1750
theorem g1751 : Good false 166658048 2181038080 2181038080 12910592 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1751 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1766 : Good false 153747456 2181038080 2181038080 25821184 33554432 33554432 :=
  good_split_t false _ _ _ _ _ _ 12910592 (by decide) n1765 g1751
theorem g1752 : Good false 153747456 2181038080 2248146944 25821184 33554432 33554432 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1752 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1767 : Good false 153747456 2181038080 2214592512 25821184 33554432 67108864 :=
  good_split_y false _ _ _ _ _ _ 33554432 (by decide) n1766 g1752
theorem g1753 : Good false 153747456 2248146944 2214592512 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1753 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1768 : Good false 153747456 2214592512 2214592512 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) n1767 g1753
theorem g1754 : Good false 205389824 2214592512 2214592512 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1754 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1769 : Good false 179568640 2214592512 2214592512 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1768 g1754
theorem g1755 : Good false 179568640 2214592512 2348810240 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1755 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1770 : Good false 179568640 2214592512 2281701376 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1769 g1755
theorem g1756 : Good false 179568640 2348810240 2281701376 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1756 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1771 : Good false 179568640 2281701376 2281701376 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1770 g1756
theorem g1757 : Good false 282853376 2281701376 2281701376 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1757 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1772 : Good false 231211008 2281701376 2281701376 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1771 g1757
theorem g1758 : Good false 231211008 2281701376 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1758 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1773 : Good false 231211008 2281701376 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1772 g1758
theorem g1759 : Good false 231211008 2550136832 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1759 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1774 : Good false 231211008 2415919104 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1773 g1759
theorem g1760 : Good false 437780480 2415919104 2415919104 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1760 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1775 : Good false 334495744 2415919104 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1774 g1760
theorem g1761 : Good false 334495744 2415919104 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1761 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1776 : Good false 334495744 2415919104 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1775 g1761
theorem g1762 : Good false 334495744 2952790016 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1762 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1777 : Good false 334495744 2684354560 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n1776 g1762
def m1778 := Range.of_good n1777
theorem g1763 : Good false 334495744 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1763 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1779 := Range.of_good g1763
theorem g1764 : Good false 334495744 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1764 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1780 := Range.of_good g1764
theorem g1765 : Good false 334495744 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1765 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1781 := Range.of_good g1765
def m1782 := Range.merge_y m1695 m1696
def m1783 := Range.merge_y m1782 m1697
def m1784 := Range.merge_y m1783 m1698
def m1785 := Range.merge_y m1784 m1764
def m1786 := Range.merge_y m1785 m1778
def m1787 := Range.merge_y m1786 m1779
def m1788 := Range.merge_y m1787 m1780
def m1789 := Range.merge_y m1788 m1781
theorem g1766 : Good false 334495744 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1766 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1790 := Range.of_good g1766
theorem g1767 : Good false 334495744 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1767 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1791 := Range.of_good g1767
theorem g1768 : Good false 334495744 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1768 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1792 := Range.of_good g1768
theorem g1769 : Good false 334495744 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1769 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1793 := Range.of_good g1769
theorem g1770 : Good false 334495744 3489660928 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1770 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1771 : Good false 334495744 4026531840 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1771 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1794 : Good false 334495744 3758096384 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1770 g1771
def m1795 := Range.of_good n1794
theorem g1772 : Good false 231211008 4026531840 2415919104 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1772 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1773 : Good false 437780480 4026531840 2415919104 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1773 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1796 : Good false 334495744 4026531840 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g1772 g1773
theorem g1774 : Good false 334495744 4026531840 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1774 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1797 : Good false 334495744 4026531840 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1796 g1774
theorem g1775 : Good false 334495744 3489660928 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1775 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1798 : Good false 334495744 3758096384 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1775 n1797
def m1799 := Range.of_good n1798
theorem g1776 : Good false 334495744 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1776 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1800 := Range.of_good g1776
theorem g1777 : Good false 334495744 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1777 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1801 := Range.of_good g1777
theorem g1778 : Good false 334495744 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1778 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1802 := Range.of_good g1778
def m1803 := Range.merge_y m1790 m1791
def m1804 := Range.merge_y m1803 m1792
def m1805 := Range.merge_y m1804 m1793
def m1806 := Range.merge_y m1805 m1795
def m1807 := Range.merge_y m1806 m1799
def m1808 := Range.merge_y m1807 m1800
def m1809 := Range.merge_y m1808 m1801
def m1810 := Range.merge_y m1809 m1802
def m1811 := Range.merge_x m39 m1694
def m1812 := Range.merge_x m1811 m1789
def m1813 := Range.merge_x m1812 m1810
theorem g1779 : Good false 747634688 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1779 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1814 := Range.of_good g1779
theorem g1780 : Good false 747634688 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1780 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1815 := Range.of_good g1780
theorem g1781 : Good false 747634688 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1781 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1816 := Range.of_good g1781
theorem g1782 : Good false 747634688 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1782 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1817 := Range.of_good g1782
theorem g1783 : Good false 747634688 536870912 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1783 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1818 := Range.of_good g1783
theorem g1784 : Good false 747634688 268435456 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1784 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1785 : Good false 747634688 805306368 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1785 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1819 : Good false 747634688 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1784 g1785
def m1820 := Range.of_good n1819
theorem g1786 : Good false 747634688 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1786 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1821 := Range.of_good g1786
theorem g1787 : Good false 747634688 536870912 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1787 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1822 := Range.of_good g1787
theorem g1788 : Good false 747634688 536870912 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1788 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1823 := Range.of_good g1788
def m1824 := Range.merge_y m1814 m1815
def m1825 := Range.merge_y m1824 m1816
def m1826 := Range.merge_y m1825 m1817
def m1827 := Range.merge_y m1826 m1818
def m1828 := Range.merge_y m1827 m1820
def m1829 := Range.merge_y m1828 m1821
def m1830 := Range.merge_y m1829 m1822
def m1831 := Range.merge_y m1830 m1823
theorem g1789 : Good false 747634688 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1789 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1832 := Range.of_good g1789
theorem g1790 : Good false 747634688 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1790 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1833 := Range.of_good g1790
theorem g1791 : Good false 747634688 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1791 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1834 := Range.of_good g1791
theorem g1792 : Good false 747634688 1610612736 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1792 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1835 := Range.of_good g1792
theorem g1793 : Good false 670171136 1811939328 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1793 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1794 : Good false 721813504 1811939328 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1794 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1836 : Good false 695992320 1811939328 1543503872 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1793 g1794
theorem g1795 : Good false 695992320 1811939328 1409286144 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1795 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1837 : Good false 695992320 1811939328 1476395008 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1795 n1836
theorem g1796 : Good false 695992320 1677721600 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1796 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1838 : Good false 695992320 1744830464 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1796 n1837
theorem g1797 : Good false 592707584 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1797 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1839 : Good false 644349952 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1797 n1838
theorem g1798 : Good false 644349952 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1798 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1840 : Good false 644349952 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1798 n1839
theorem g1799 : Good false 566886400 1946157056 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1799 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1800 : Good false 618528768 1946157056 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1800 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1841 : Good false 592707584 1946157056 1543503872 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1799 g1800
theorem g1801 : Good false 592707584 1946157056 1409286144 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1801 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1842 : Good false 592707584 1946157056 1476395008 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1801 n1841
theorem g1802 : Good false 592707584 2080374784 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1802 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1843 : Good false 592707584 2013265920 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1842 g1802
theorem g1803 : Good false 670171136 1946157056 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1803 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1804 : Good false 721813504 1946157056 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1804 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1844 : Good false 695992320 1946157056 1543503872 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1803 g1804
theorem g1805 : Good false 695992320 1946157056 1409286144 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1805 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1845 : Good false 695992320 1946157056 1476395008 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1805 n1844
theorem g1806 : Good false 695992320 2080374784 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1806 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1846 : Good false 695992320 2013265920 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1845 g1806
theorem n1847 : Good false 644349952 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1843 n1846
theorem g1807 : Good false 644349952 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1807 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1848 : Good false 644349952 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1807 n1847
theorem n1849 : Good false 644349952 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1840 n1848
theorem g1808 : Good false 773455872 1811939328 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1808 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1809 : Good false 825098240 1811939328 1543503872 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1809 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1850 : Good false 799277056 1811939328 1543503872 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1808 g1809
theorem g1810 : Good false 799277056 1811939328 1409286144 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1810 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1851 : Good false 799277056 1811939328 1476395008 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1810 n1850
theorem g1811 : Good false 799277056 1677721600 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1811 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1852 : Good false 799277056 1744830464 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1811 n1851
theorem g1812 : Good false 902561792 1677721600 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1812 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1813 : Good false 902561792 1811939328 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1813 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1853 : Good false 902561792 1744830464 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1812 g1813
theorem n1854 : Good false 850919424 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1852 n1853
theorem g1814 : Good false 850919424 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1814 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1855 : Good false 850919424 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1814 n1854
theorem g1815 : Good false 799277056 1946157056 1409286144 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1815 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1816 : Good false 799277056 1946157056 1543503872 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1816 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1856 : Good false 799277056 1946157056 1476395008 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1815 g1816
theorem g1817 : Good false 799277056 2080374784 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1817 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1857 : Good false 799277056 2013265920 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1856 g1817
theorem g1818 : Good false 902561792 1946157056 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1818 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1819 : Good false 902561792 2080374784 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1819 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1858 : Good false 902561792 2013265920 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1818 g1819
theorem n1859 : Good false 850919424 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1857 n1858
theorem g1820 : Good false 850919424 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1820 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1860 : Good false 850919424 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1820 n1859
theorem n1861 : Good false 850919424 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1855 n1860
theorem n1862 : Good false 747634688 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1849 n1861
theorem g1821 : Good false 566886400 1778384896 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1821 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1822 : Good false 566886400 1845493760 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1822 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1863 : Good false 566886400 1811939328 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1821 g1822
theorem g1823 : Good false 618528768 1778384896 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1823 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1824 : Good false 618528768 1845493760 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1824 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1864 : Good false 618528768 1811939328 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1823 g1824
theorem n1865 : Good false 592707584 1811939328 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1863 n1864
theorem g1825 : Good false 566886400 1778384896 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1825 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1826 : Good false 566886400 1845493760 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1826 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1866 : Good false 566886400 1811939328 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1825 g1826
theorem g1827 : Good false 618528768 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1827 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1867 : Good false 592707584 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1866 g1827
theorem n1868 : Good false 592707584 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1865 n1867
theorem g1828 : Good false 592707584 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1828 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1869 : Good false 592707584 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1828 n1868
theorem g1829 : Good false 670171136 1811939328 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1829 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1830 : Good false 721813504 1811939328 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1830 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1870 : Good false 695992320 1811939328 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1829 g1830
theorem g1831 : Good false 670171136 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1831 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1832 : Good false 721813504 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1832 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1871 : Good false 695992320 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1831 g1832
theorem n1872 : Good false 695992320 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1870 n1871
theorem g1833 : Good false 695992320 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1833 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1873 : Good false 695992320 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1833 n1872
theorem n1874 : Good false 644349952 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1869 n1873
theorem g1834 : Good false 566886400 1811939328 1946157056 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1834 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1835 : Good false 618528768 1811939328 1946157056 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1835 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1875 : Good false 592707584 1811939328 1946157056 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1834 g1835
theorem g1836 : Good false 592707584 1811939328 2080374784 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1836 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1876 : Good false 592707584 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1875 g1836
theorem g1837 : Good false 592707584 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1837 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1877 : Good false 592707584 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1837 n1876
theorem g1838 : Good false 695992320 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1838 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1839 : Good false 695992320 1811939328 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1839 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1878 : Good false 695992320 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1838 g1839
theorem n1879 : Good false 644349952 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1877 n1878
theorem n1880 : Good false 644349952 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1874 n1879
theorem g1840 : Good false 566886400 1912602624 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1840 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1841 : Good false 566886400 1979711488 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1841 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1881 : Good false 566886400 1946157056 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1840 g1841
theorem g1842 : Good false 618528768 1912602624 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1842 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1843 : Good false 618528768 1979711488 1677721600 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1843 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1882 : Good false 618528768 1946157056 1677721600 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1842 g1843
theorem n1883 : Good false 592707584 1946157056 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1881 n1882
theorem g1844 : Good false 566886400 1912602624 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1844 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1845 : Good false 566886400 1979711488 1811939328 25821184 33554432 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1845 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1884 : Good false 566886400 1946157056 1811939328 25821184 67108864 67108864 :=
  good_split_x false _ _ _ _ _ _ 33554432 (by decide) g1844 g1845
theorem g1846 : Good false 618528768 1946157056 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1846 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1885 : Good false 592707584 1946157056 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) n1884 g1846
theorem n1886 : Good false 592707584 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1883 n1885
theorem g1847 : Good false 566886400 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1847 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1848 : Good false 618528768 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1848 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1887 : Good false 592707584 2080374784 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1847 g1848
theorem g1849 : Good false 566886400 2080374784 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1849 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1850 : Good false 618528768 2080374784 1811939328 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1850 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1888 : Good false 592707584 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1849 g1850
theorem n1889 : Good false 592707584 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1887 n1888
theorem n1890 : Good false 592707584 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1886 n1889
theorem g1851 : Good false 670171136 1946157056 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1851 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1852 : Good false 721813504 1946157056 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1852 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1891 : Good false 695992320 1946157056 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1851 g1852
theorem g1853 : Good false 695992320 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1853 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1892 : Good false 695992320 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1891 g1853
theorem g1854 : Good false 670171136 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1854 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1855 : Good false 721813504 2080374784 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1855 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1893 : Good false 695992320 2080374784 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1854 g1855
theorem g1856 : Good false 695992320 2080374784 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1856 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1894 : Good false 695992320 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1893 g1856
theorem n1895 : Good false 695992320 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1892 n1894
theorem n1896 : Good false 644349952 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1890 n1895
theorem g1857 : Good false 592707584 1946157056 1946157056 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1857 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1858 : Good false 592707584 1946157056 2080374784 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1858 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1897 : Good false 592707584 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1857 g1858
theorem g1859 : Good false 592707584 2080374784 1946157056 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1859 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1860 : Good false 592707584 2080374784 2080374784 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1860 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1898 : Good false 592707584 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1859 g1860
theorem n1899 : Good false 592707584 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1897 n1898
theorem g1861 : Good false 695992320 1946157056 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1861 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1862 : Good false 695992320 2080374784 2013265920 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1862 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1900 : Good false 695992320 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1861 g1862
theorem n1901 : Good false 644349952 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1899 n1900
theorem n1902 : Good false 644349952 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1896 n1901
theorem n1903 : Good false 644349952 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1880 n1902
theorem g1863 : Good false 799277056 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1863 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1864 : Good false 799277056 1811939328 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1864 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1904 : Good false 799277056 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1863 g1864
theorem g1865 : Good false 799277056 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1865 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1905 : Good false 799277056 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1865 n1904
theorem g1866 : Good false 902561792 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1866 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1867 : Good false 902561792 1811939328 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1867 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1906 : Good false 902561792 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1866 g1867
theorem n1907 : Good false 850919424 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1905 n1906
theorem g1868 : Good false 799277056 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1868 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1869 : Good false 902561792 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1869 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1908 : Good false 850919424 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1868 g1869
theorem n1909 : Good false 850919424 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1907 n1908
theorem g1870 : Good false 799277056 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1870 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1871 : Good false 799277056 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1871 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1910 : Good false 799277056 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1870 g1871
theorem g1872 : Good false 799277056 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1872 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1873 : Good false 799277056 2080374784 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1873 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1911 : Good false 799277056 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1872 g1873
theorem n1912 : Good false 799277056 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1910 n1911
theorem g1874 : Good false 902561792 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1874 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1875 : Good false 902561792 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1875 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1913 : Good false 902561792 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1874 g1875
theorem n1914 : Good false 850919424 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1912 n1913
theorem g1876 : Good false 850919424 2013265920 2013265920 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1876 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1915 : Good false 850919424 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1914 g1876
theorem n1916 : Good false 850919424 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1909 n1915
theorem n1917 : Good false 747634688 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1903 n1916
theorem n1918 : Good false 747634688 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1862 n1917
theorem g1877 : Good false 747634688 1342177280 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1877 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1919 : Good false 747634688 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1877 n1918
def m1920 := Range.of_good n1919
theorem g1878 : Good false 747634688 1342177280 2415919104 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1878 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1879 : Good false 747634688 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1879 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1921 : Good false 747634688 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g1878 g1879
theorem g1880 : Good false 644349952 1744830464 2281701376 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1880 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1881 : Good false 644349952 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1881 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1922 : Good false 644349952 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1880 g1881
theorem g1882 : Good false 644349952 2013265920 2415919104 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1882 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1923 : Good false 644349952 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1922 g1882
theorem g1883 : Good false 850919424 1879048192 2415919104 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1883 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1924 : Good false 747634688 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1923 g1883
theorem g1884 : Good false 747634688 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1884 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1925 : Good false 747634688 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1924 g1884
theorem n1926 : Good false 747634688 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n1921 n1925
def m1927 := Range.of_good n1926
theorem g1885 : Good false 747634688 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1885 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1928 := Range.of_good g1885
theorem g1886 : Good false 747634688 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1886 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1929 := Range.of_good g1886
theorem g1887 : Good false 747634688 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1887 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1930 := Range.of_good g1887
def m1931 := Range.merge_y m1832 m1833
def m1932 := Range.merge_y m1931 m1834
def m1933 := Range.merge_y m1932 m1835
def m1934 := Range.merge_y m1933 m1920
def m1935 := Range.merge_y m1934 m1927
def m1936 := Range.merge_y m1935 m1928
def m1937 := Range.merge_y m1936 m1929
def m1938 := Range.merge_y m1937 m1930
theorem g1888 : Good false 747634688 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1888 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1939 := Range.of_good g1888
theorem g1889 : Good false 747634688 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1889 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1940 := Range.of_good g1889
theorem g1890 : Good false 747634688 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1890 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1941 := Range.of_good g1890
theorem g1891 : Good false 747634688 2684354560 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1891 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1942 := Range.of_good g1891
theorem g1892 : Good false 644349952 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1892 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1893 : Good false 644349952 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1893 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1943 : Good false 644349952 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1892 g1893
theorem g1894 : Good false 644349952 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1894 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1944 : Good false 644349952 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1943 g1894
theorem g1895 : Good false 799277056 2281701376 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1895 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1896 : Good false 902561792 2281701376 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1896 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1945 : Good false 850919424 2281701376 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1895 g1896
theorem g1897 : Good false 850919424 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1897 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1946 : Good false 850919424 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1897 n1945
theorem g1898 : Good false 850919424 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1898 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1947 : Good false 850919424 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1946 g1898
theorem n1948 : Good false 747634688 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1944 n1947
theorem g1899 : Good false 566886400 2214592512 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1899 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1900 : Good false 618528768 2214592512 1677721600 25821184 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1900 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1949 : Good false 592707584 2214592512 1677721600 51642368 67108864 67108864 :=
  good_split_t false _ _ _ _ _ _ 25821184 (by decide) g1899 g1900
theorem g1901 : Good false 592707584 2214592512 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1901 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1950 : Good false 592707584 2214592512 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) n1949 g1901
theorem g1902 : Good false 592707584 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1902 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1951 : Good false 592707584 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1950 g1902
theorem g1903 : Good false 695992320 2214592512 1677721600 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1903 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1904 : Good false 695992320 2214592512 1811939328 51642368 67108864 67108864 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1904 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1952 : Good false 695992320 2214592512 1744830464 51642368 67108864 134217728 :=
  good_split_y false _ _ _ _ _ _ 67108864 (by decide) g1903 g1904
theorem g1905 : Good false 695992320 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1905 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1953 : Good false 695992320 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) n1952 g1905
theorem n1954 : Good false 644349952 2281701376 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1951 n1953
theorem g1906 : Good false 644349952 2281701376 2013265920 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1906 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1955 : Good false 644349952 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1954 g1906
theorem g1907 : Good false 644349952 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1907 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1956 : Good false 644349952 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1955 g1907
theorem g1908 : Good false 799277056 2214592512 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1908 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1909 : Good false 799277056 2348810240 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1909 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1957 : Good false 799277056 2281701376 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1908 g1909
theorem g1910 : Good false 902561792 2281701376 1744830464 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1910 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1958 : Good false 850919424 2281701376 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n1957 g1910
theorem g1911 : Good false 850919424 2281701376 2013265920 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1911 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1959 : Good false 850919424 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n1958 g1911
theorem g1912 : Good false 850919424 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1912 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1960 : Good false 850919424 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n1959 g1912
theorem n1961 : Good false 747634688 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n1956 n1960
theorem n1962 : Good false 747634688 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n1948 n1961
theorem g1913 : Good false 747634688 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1913 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n1963 : Good false 747634688 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n1962 g1913
def m1964 := Range.of_good n1963
theorem g1914 : Good false 747634688 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1914 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1965 := Range.of_good g1914
theorem g1915 : Good false 747634688 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1915 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1966 := Range.of_good g1915
theorem g1916 : Good false 747634688 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1916 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1967 := Range.of_good g1916
theorem g1917 : Good false 747634688 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1917 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1968 := Range.of_good g1917
def m1969 := Range.merge_y m1939 m1940
def m1970 := Range.merge_y m1969 m1941
def m1971 := Range.merge_y m1970 m1942
def m1972 := Range.merge_y m1971 m1964
def m1973 := Range.merge_y m1972 m1965
def m1974 := Range.merge_y m1973 m1966
def m1975 := Range.merge_y m1974 m1967
def m1976 := Range.merge_y m1975 m1968
theorem g1918 : Good false 747634688 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1918 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1977 := Range.of_good g1918
theorem g1919 : Good false 747634688 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1919 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1978 := Range.of_good g1919
theorem g1920 : Good false 747634688 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1920 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1979 := Range.of_good g1920
theorem g1921 : Good false 747634688 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1921 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1980 := Range.of_good g1921
theorem g1922 : Good false 747634688 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1922 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1981 := Range.of_good g1922
theorem g1923 : Good false 747634688 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1923 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1982 := Range.of_good g1923
theorem g1924 : Good false 747634688 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1924 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1983 := Range.of_good g1924
theorem g1925 : Good false 747634688 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1925 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1984 := Range.of_good g1925
theorem g1926 : Good false 747634688 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1926 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1985 := Range.of_good g1926
def m1986 := Range.merge_y m1977 m1978
def m1987 := Range.merge_y m1986 m1979
def m1988 := Range.merge_y m1987 m1980
def m1989 := Range.merge_y m1988 m1981
def m1990 := Range.merge_y m1989 m1982
def m1991 := Range.merge_y m1990 m1983
def m1992 := Range.merge_y m1991 m1984
def m1993 := Range.merge_y m1992 m1985
def m1994 := Range.merge_x m1831 m1938
def m1995 := Range.merge_x m1994 m1976
def m1996 := Range.merge_x m1995 m1993
theorem g1927 : Good false 1160773632 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1927 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1997 := Range.of_good g1927
theorem g1928 : Good false 1160773632 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1928 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1998 := Range.of_good g1928
theorem g1929 : Good false 1160773632 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1929 (by decide) (by decide) (by decide) (by decide) (by decide)
def m1999 := Range.of_good g1929
theorem g1930 : Good false 1160773632 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1930 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2000 := Range.of_good g1930
theorem g1931 : Good false 1160773632 536870912 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1931 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2001 := Range.of_good g1931
theorem g1932 : Good false 1264058368 671088640 2952790016 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1932 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1933 : Good false 1264058368 939524096 2952790016 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1933 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2002 : Good false 1264058368 805306368 2952790016 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g1932 g1933
theorem g1934 : Good false 1057488896 805306368 2952790016 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1934 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2003 : Good false 1160773632 805306368 2952790016 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g1934 n2002
theorem g1935 : Good false 1160773632 805306368 2415919104 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1935 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2004 : Good false 1160773632 805306368 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g1935 n2003
theorem g1936 : Good false 1160773632 268435456 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1936 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2005 : Good false 1160773632 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1936 n2004
def m2006 := Range.of_good n2005
theorem g1937 : Good false 1160773632 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1937 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2007 := Range.of_good g1937
theorem g1938 : Good false 1160773632 268435456 4831838208 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1938 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1939 : Good false 1160773632 805306368 4831838208 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1939 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2008 : Good false 1160773632 536870912 4831838208 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g1938 g1939
def m2009 := Range.of_good n2008
theorem g1940 : Good false 1160773632 536870912 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1940 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2010 := Range.of_good g1940
def m2011 := Range.merge_y m1997 m1998
def m2012 := Range.merge_y m2011 m1999
def m2013 := Range.merge_y m2012 m2000
def m2014 := Range.merge_y m2013 m2001
def m2015 := Range.merge_y m2014 m2006
def m2016 := Range.merge_y m2015 m2007
def m2017 := Range.merge_y m2016 m2009
def m2018 := Range.merge_y m2017 m2010
theorem g1941 : Good false 1160773632 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1941 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2019 := Range.of_good g1941
theorem g1942 : Good false 1160773632 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1942 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2020 := Range.of_good g1942
theorem g1943 : Good false 1160773632 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1943 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2021 := Range.of_good g1943
theorem g1944 : Good false 1160773632 1610612736 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1944 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2022 := Range.of_good g1944
theorem g1945 : Good false 1057488896 1342177280 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1945 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1946 : Good false 1264058368 1342177280 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1946 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2023 : Good false 1160773632 1342177280 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g1945 g1946
theorem g1947 : Good false 1160773632 1342177280 1342177280 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1947 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2024 : Good false 1160773632 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g1947 n2023
theorem g1948 : Good false 1005846528 1677721600 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1948 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1949 : Good false 1005846528 1811939328 1476395008 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1949 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2025 : Good false 1005846528 1744830464 1476395008 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1948 g1949
theorem g1950 : Good false 1109131264 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1950 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2026 : Good false 1057488896 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n2025 g1950
theorem g1951 : Good false 1057488896 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1951 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2027 : Good false 1057488896 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1951 n2026
theorem g1952 : Good false 1005846528 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1952 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1953 : Good false 1109131264 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1953 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2028 : Good false 1057488896 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1952 g1953
theorem g1954 : Good false 1057488896 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1954 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2029 : Good false 1057488896 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1954 n2028
theorem n2030 : Good false 1057488896 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2027 n2029
theorem g1955 : Good false 1264058368 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1955 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1956 : Good false 1264058368 1744830464 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1956 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2031 : Good false 1264058368 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1955 g1956
theorem g1957 : Good false 1264058368 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1957 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1958 : Good false 1264058368 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1958 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2032 : Good false 1264058368 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1957 g1958
theorem n2033 : Good false 1264058368 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2031 n2032
theorem n2034 : Good false 1160773632 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2030 n2033
theorem g1959 : Good false 1005846528 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1959 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1960 : Good false 1109131264 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1960 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2035 : Good false 1057488896 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g1959 g1960
theorem g1961 : Good false 1057488896 1744830464 2013265920 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1961 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2036 : Good false 1057488896 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n2035 g1961
theorem g1962 : Good false 1005846528 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1962 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1963 : Good false 1005846528 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1963 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2037 : Good false 1005846528 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g1962 g1963
theorem g1964 : Good false 1109131264 2013265920 1744830464 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1964 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2038 : Good false 1057488896 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n2037 g1964
theorem g1965 : Good false 1057488896 2013265920 2013265920 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1965 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2039 : Good false 1057488896 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n2038 g1965
theorem n2040 : Good false 1057488896 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2036 n2039
theorem g1966 : Good false 1264058368 1744830464 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1966 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1967 : Good false 1264058368 2013265920 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1967 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2041 : Good false 1264058368 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g1966 g1967
theorem n2042 : Good false 1160773632 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2040 n2041
theorem n2043 : Good false 1160773632 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2034 n2042
theorem n2044 : Good false 1160773632 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2024 n2043
def m2045 := Range.of_good n2044
theorem g1968 : Good false 1160773632 1610612736 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1968 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2046 := Range.of_good g1968
theorem g1969 : Good false 1160773632 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1969 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2047 := Range.of_good g1969
theorem g1970 : Good false 1160773632 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1970 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2048 := Range.of_good g1970
theorem g1971 : Good false 1160773632 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1971 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2049 := Range.of_good g1971
def m2050 := Range.merge_y m2019 m2020
def m2051 := Range.merge_y m2050 m2021
def m2052 := Range.merge_y m2051 m2022
def m2053 := Range.merge_y m2052 m2045
def m2054 := Range.merge_y m2053 m2046
def m2055 := Range.merge_y m2054 m2047
def m2056 := Range.merge_y m2055 m2048
def m2057 := Range.merge_y m2056 m2049
theorem g1972 : Good false 1160773632 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1972 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2058 := Range.of_good g1972
theorem g1973 : Good false 1160773632 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1973 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2059 := Range.of_good g1973
theorem g1974 : Good false 1160773632 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1974 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2060 := Range.of_good g1974
theorem g1975 : Good false 1160773632 2684354560 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1975 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2061 := Range.of_good g1975
theorem g1976 : Good false 1057488896 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1976 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1977 : Good false 1057488896 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1977 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2062 : Good false 1057488896 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1976 g1977
theorem g1978 : Good false 1057488896 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1978 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2063 : Good false 1057488896 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2062 g1978
theorem g1979 : Good false 1264058368 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1979 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1980 : Good false 1264058368 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1980 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2064 : Good false 1264058368 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g1979 g1980
theorem g1981 : Good false 1264058368 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1981 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2065 : Good false 1264058368 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2064 g1981
theorem n2066 : Good false 1160773632 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2063 n2065
theorem g1982 : Good false 1057488896 2281701376 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1982 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g1983 : Good false 1057488896 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1983 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2067 : Good false 1057488896 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g1982 g1983
theorem g1984 : Good false 1264058368 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1984 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2068 : Good false 1160773632 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2067 g1984
theorem n2069 : Good false 1160773632 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2066 n2068
theorem g1985 : Good false 1160773632 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1985 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2070 : Good false 1160773632 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2069 g1985
def m2071 := Range.of_good n2070
theorem g1986 : Good false 1160773632 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1986 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2072 := Range.of_good g1986
theorem g1987 : Good false 1160773632 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1987 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2073 := Range.of_good g1987
theorem g1988 : Good false 1160773632 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1988 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2074 := Range.of_good g1988
theorem g1989 : Good false 1160773632 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1989 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2075 := Range.of_good g1989
def m2076 := Range.merge_y m2058 m2059
def m2077 := Range.merge_y m2076 m2060
def m2078 := Range.merge_y m2077 m2061
def m2079 := Range.merge_y m2078 m2071
def m2080 := Range.merge_y m2079 m2072
def m2081 := Range.merge_y m2080 m2073
def m2082 := Range.merge_y m2081 m2074
def m2083 := Range.merge_y m2082 m2075
theorem g1990 : Good false 1160773632 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1990 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2084 := Range.of_good g1990
theorem g1991 : Good false 1160773632 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1991 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2085 := Range.of_good g1991
theorem g1992 : Good false 1160773632 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1992 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2086 := Range.of_good g1992
theorem g1993 : Good false 1160773632 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1993 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2087 := Range.of_good g1993
theorem g1994 : Good false 1160773632 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1994 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2088 := Range.of_good g1994
theorem g1995 : Good false 1160773632 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1995 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2089 := Range.of_good g1995
theorem g1996 : Good false 1160773632 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1996 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2090 := Range.of_good g1996
theorem g1997 : Good false 1160773632 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1997 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2091 := Range.of_good g1997
theorem g1998 : Good false 1160773632 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1998 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2092 := Range.of_good g1998
def m2093 := Range.merge_y m2084 m2085
def m2094 := Range.merge_y m2093 m2086
def m2095 := Range.merge_y m2094 m2087
def m2096 := Range.merge_y m2095 m2088
def m2097 := Range.merge_y m2096 m2089
def m2098 := Range.merge_y m2097 m2090
def m2099 := Range.merge_y m2098 m2091
def m2100 := Range.merge_y m2099 m2092
def m2101 := Range.merge_x m2018 m2057
def m2102 := Range.merge_x m2101 m2083
def m2103 := Range.merge_x m2102 m2100
theorem g1999 : Good false 1573912576 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c1999 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2104 := Range.of_good g1999
theorem g2000 : Good false 1573912576 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2000 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2105 := Range.of_good g2000
theorem g2001 : Good false 1573912576 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2001 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2106 := Range.of_good g2001
theorem g2002 : Good false 1573912576 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2002 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2107 := Range.of_good g2002
theorem g2003 : Good false 1573912576 536870912 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2003 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2108 := Range.of_good g2003
theorem g2004 : Good false 1418985472 402653184 3087007744 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2004 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2005 : Good false 1522270208 402653184 3087007744 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2005 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2109 : Good false 1470627840 402653184 3087007744 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g2004 g2005
theorem g2006 : Good false 1470627840 402653184 2818572288 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2006 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2110 : Good false 1470627840 402653184 2952790016 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2006 n2109
theorem g2007 : Good false 1470627840 134217728 2952790016 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2007 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2111 : Good false 1470627840 268435456 2952790016 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g2007 n2110
theorem g2008 : Good false 1625554944 67108864 3087007744 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2008 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2009 : Good false 1625554944 201326592 3087007744 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2009 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2112 : Good false 1625554944 134217728 3087007744 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g2008 g2009
theorem g2010 : Good false 1728839680 67108864 3087007744 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2010 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2011 : Good false 1728839680 201326592 3087007744 51642368 67108864 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2011 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2113 : Good false 1728839680 134217728 3087007744 51642368 134217728 134217728 :=
  good_split_x false _ _ _ _ _ _ 67108864 (by decide) g2010 g2011
theorem n2114 : Good false 1677197312 134217728 3087007744 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) n2112 n2113
theorem g2012 : Good false 1677197312 134217728 2818572288 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2012 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2115 : Good false 1677197312 134217728 2952790016 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2012 n2114
theorem g2013 : Good false 1677197312 402653184 2952790016 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2013 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2116 : Good false 1677197312 268435456 2952790016 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2115 g2013
theorem n2117 : Good false 1573912576 268435456 2952790016 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2111 n2116
theorem g2014 : Good false 1573912576 268435456 2415919104 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2014 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2118 : Good false 1573912576 268435456 2684354560 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g2014 n2117
theorem g2015 : Good false 1573912576 805306368 2684354560 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2015 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2119 : Good false 1573912576 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2118 g2015
def m2120 := Range.of_good n2119
theorem g2016 : Good false 1573912576 268435456 3489660928 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2016 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2017 : Good false 1573912576 268435456 4026531840 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2017 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2121 : Good false 1573912576 268435456 3758096384 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g2016 g2017
theorem g2018 : Good false 1573912576 805306368 3758096384 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2018 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2122 : Good false 1573912576 536870912 3758096384 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2121 g2018
def m2123 := Range.of_good n2122
theorem g2019 : Good false 1677197312 134217728 4563402752 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2019 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2020 : Good false 1677197312 402653184 4563402752 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2020 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2124 : Good false 1677197312 268435456 4563402752 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g2019 g2020
theorem g2021 : Good false 1470627840 268435456 4563402752 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2021 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2125 : Good false 1573912576 268435456 4563402752 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g2021 n2124
theorem g2022 : Good false 1677197312 134217728 4966055936 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2022 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2023 : Good false 1677197312 134217728 5234491392 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2023 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2126 : Good false 1677197312 134217728 5100273664 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2022 g2023
theorem g2024 : Good false 1677197312 402653184 5100273664 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2024 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2127 : Good false 1677197312 268435456 5100273664 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2126 g2024
theorem g2025 : Good false 1470627840 268435456 5100273664 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2025 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2128 : Good false 1573912576 268435456 5100273664 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g2025 n2127
theorem n2129 : Good false 1573912576 268435456 4831838208 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2125 n2128
theorem g2026 : Good false 1573912576 805306368 4831838208 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2026 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2130 : Good false 1573912576 536870912 4831838208 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2129 g2026
def m2131 := Range.of_good n2130
theorem g2027 : Good false 1677197312 134217728 5502926848 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2027 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2028 : Good false 1677197312 134217728 5771362304 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2028 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2132 : Good false 1677197312 134217728 5637144576 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2027 g2028
theorem g2029 : Good false 1677197312 402653184 5637144576 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2029 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2133 : Good false 1677197312 268435456 5637144576 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2132 g2029
theorem g2030 : Good false 1470627840 268435456 5637144576 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2030 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2134 : Good false 1573912576 268435456 5637144576 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g2030 n2133
theorem g2031 : Good false 1573912576 268435456 6174015488 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2031 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2135 : Good false 1573912576 268435456 5905580032 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2134 g2031
theorem g2032 : Good false 1573912576 805306368 5905580032 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2032 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2136 : Good false 1573912576 536870912 5905580032 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2135 g2032
def m2137 := Range.of_good n2136
def m2138 := Range.merge_y m2104 m2105
def m2139 := Range.merge_y m2138 m2106
def m2140 := Range.merge_y m2139 m2107
def m2141 := Range.merge_y m2140 m2108
def m2142 := Range.merge_y m2141 m2120
def m2143 := Range.merge_y m2142 m2123
def m2144 := Range.merge_y m2143 m2131
def m2145 := Range.merge_y m2144 m2137
theorem g2033 : Good false 1573912576 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2033 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2146 := Range.of_good g2033
theorem g2034 : Good false 1573912576 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2034 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2147 := Range.of_good g2034
theorem g2035 : Good false 1573912576 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2035 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2148 := Range.of_good g2035
theorem g2036 : Good false 1470627840 1879048192 805306368 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2036 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2037 : Good false 1677197312 1879048192 805306368 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2037 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2149 : Good false 1573912576 1879048192 805306368 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g2036 g2037
theorem g2038 : Good false 1573912576 1879048192 268435456 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2038 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2150 : Good false 1573912576 1879048192 536870912 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g2038 n2149
theorem g2039 : Good false 1573912576 1342177280 536870912 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2039 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2151 : Good false 1573912576 1610612736 536870912 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) g2039 n2150
def m2152 := Range.of_good n2151
theorem g2040 : Good false 1573912576 1342177280 1342177280 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2040 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2041 : Good false 1573912576 1342177280 1879048192 206569472 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2041 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2153 : Good false 1573912576 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) g2040 g2041
theorem g2042 : Good false 1470627840 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2042 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2043 : Good false 1470627840 1744830464 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2043 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2154 : Good false 1470627840 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2042 g2043
theorem g2044 : Good false 1470627840 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2044 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2045 : Good false 1470627840 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2045 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2155 : Good false 1470627840 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2044 g2045
theorem n2156 : Good false 1470627840 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2154 n2155
theorem g2046 : Good false 1677197312 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2046 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2047 : Good false 1677197312 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2047 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2157 : Good false 1677197312 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2046 g2047
theorem g2048 : Good false 1677197312 1744830464 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2048 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2158 : Good false 1677197312 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g2048 n2157
theorem n2159 : Good false 1573912576 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2156 n2158
theorem g2049 : Good false 1470627840 1744830464 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2049 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2050 : Good false 1470627840 2013265920 1879048192 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2050 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2160 : Good false 1470627840 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) g2049 g2050
theorem g2051 : Good false 1677197312 1879048192 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2051 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2161 : Good false 1573912576 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2160 g2051
theorem n2162 : Good false 1573912576 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2159 n2161
theorem n2163 : Good false 1573912576 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2153 n2162
def m2164 := Range.of_good n2163
theorem g2052 : Good false 1573912576 1610612736 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2052 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2165 := Range.of_good g2052
theorem g2053 : Good false 1573912576 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2053 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2166 := Range.of_good g2053
theorem g2054 : Good false 1573912576 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2054 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2167 := Range.of_good g2054
theorem g2055 : Good false 1573912576 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2055 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2168 := Range.of_good g2055
def m2169 := Range.merge_y m2146 m2147
def m2170 := Range.merge_y m2169 m2148
def m2171 := Range.merge_y m2170 m2152
def m2172 := Range.merge_y m2171 m2164
def m2173 := Range.merge_y m2172 m2165
def m2174 := Range.merge_y m2173 m2166
def m2175 := Range.merge_y m2174 m2167
def m2176 := Range.merge_y m2175 m2168
theorem g2056 : Good false 1573912576 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2056 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2177 := Range.of_good g2056
theorem g2057 : Good false 1573912576 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2057 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2178 := Range.of_good g2057
theorem g2058 : Good false 1573912576 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2058 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2179 := Range.of_good g2058
theorem g2059 : Good false 1573912576 2684354560 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2059 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2180 := Range.of_good g2059
theorem g2060 : Good false 1470627840 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2060 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2061 : Good false 1470627840 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2061 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2181 : Good false 1470627840 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) g2060 g2061
theorem g2062 : Good false 1470627840 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2062 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2182 : Good false 1470627840 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2181 g2062
theorem g2063 : Good false 1625554944 2281701376 1207959552 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2063 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2064 : Good false 1728839680 2281701376 1207959552 51642368 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2064 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2183 : Good false 1677197312 2281701376 1207959552 103284736 134217728 134217728 :=
  good_split_t false _ _ _ _ _ _ 51642368 (by decide) g2063 g2064
theorem g2065 : Good false 1677197312 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2065 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2184 : Good false 1677197312 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y false _ _ _ _ _ _ 134217728 (by decide) n2183 g2065
theorem g2066 : Good false 1677197312 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2066 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2185 : Good false 1677197312 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x false _ _ _ _ _ _ 134217728 (by decide) n2184 g2066
theorem n2186 : Good false 1573912576 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) n2182 n2185
theorem g2067 : Good false 1470627840 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2067 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2068 : Good false 1677197312 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2068 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2187 : Good false 1573912576 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t false _ _ _ _ _ _ 103284736 (by decide) g2067 g2068
theorem n2188 : Good false 1573912576 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y false _ _ _ _ _ _ 268435456 (by decide) n2186 n2187
theorem g2069 : Good false 1573912576 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2069 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2189 : Good false 1573912576 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x false _ _ _ _ _ _ 268435456 (by decide) n2188 g2069
def m2190 := Range.of_good n2189
theorem g2070 : Good false 1573912576 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2070 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2191 := Range.of_good g2070
theorem g2071 : Good false 1573912576 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2071 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2192 := Range.of_good g2071
theorem g2072 : Good false 1573912576 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2072 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2193 := Range.of_good g2072
theorem g2073 : Good false 1573912576 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2073 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2194 := Range.of_good g2073
def m2195 := Range.merge_y m2177 m2178
def m2196 := Range.merge_y m2195 m2179
def m2197 := Range.merge_y m2196 m2180
def m2198 := Range.merge_y m2197 m2190
def m2199 := Range.merge_y m2198 m2191
def m2200 := Range.merge_y m2199 m2192
def m2201 := Range.merge_y m2200 m2193
def m2202 := Range.merge_y m2201 m2194
theorem g2074 : Good false 1573912576 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2074 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2203 := Range.of_good g2074
theorem g2075 : Good false 1573912576 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2075 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2204 := Range.of_good g2075
theorem g2076 : Good false 1573912576 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2076 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2205 := Range.of_good g2076
theorem g2077 : Good false 1573912576 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2077 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2206 := Range.of_good g2077
theorem g2078 : Good false 1573912576 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2078 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2207 := Range.of_good g2078
theorem g2079 : Good false 1573912576 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2079 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2208 := Range.of_good g2079
theorem g2080 : Good false 1573912576 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2080 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2209 := Range.of_good g2080
theorem g2081 : Good false 1573912576 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2081 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2210 := Range.of_good g2081
theorem g2082 : Good false 1573912576 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound false 60 _ _ _ _ _ _ Data.c2082 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2211 := Range.of_good g2082
def m2212 := Range.merge_y m2203 m2204
def m2213 := Range.merge_y m2212 m2205
def m2214 := Range.merge_y m2213 m2206
def m2215 := Range.merge_y m2214 m2207
def m2216 := Range.merge_y m2215 m2208
def m2217 := Range.merge_y m2216 m2209
def m2218 := Range.merge_y m2217 m2210
def m2219 := Range.merge_y m2218 m2211
def m2220 := Range.merge_x m2145 m2176
def m2221 := Range.merge_x m2220 m2202
def m2222 := Range.merge_x m2221 m2219
def m2223 := Range.merge_t m1813 m1996
def m2224 := Range.merge_t m2223 m2103
def m2225 := Range.merge_t m2224 m2222
theorem g2083 : Good true 334495744 (-2684354560) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2083 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2226 := Range.of_good g2083
theorem g2084 : Good true 334495744 (-2684354560) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2084 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2227 := Range.of_good g2084
theorem g2085 : Good true 334495744 (-2684354560) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2085 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2228 := Range.of_good g2085
theorem g2086 : Good true 334495744 (-2684354560) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2086 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2229 := Range.of_good g2086
theorem g2087 : Good true 334495744 (-2684354560) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2087 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2230 := Range.of_good g2087
theorem g2088 : Good true 334495744 (-2684354560) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2088 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2231 := Range.of_good g2088
theorem g2089 : Good true 334495744 (-2684354560) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2089 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2232 := Range.of_good g2089
theorem g2090 : Good true 334495744 (-2684354560) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2090 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2233 := Range.of_good g2090
theorem g2091 : Good true 334495744 (-2684354560) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2091 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2234 := Range.of_good g2091
def m2235 := Range.merge_y m2226 m2227
def m2236 := Range.merge_y m2235 m2228
def m2237 := Range.merge_y m2236 m2229
def m2238 := Range.merge_y m2237 m2230
def m2239 := Range.merge_y m2238 m2231
def m2240 := Range.merge_y m2239 m2232
def m2241 := Range.merge_y m2240 m2233
def m2242 := Range.merge_y m2241 m2234
theorem g2092 : Good true 334495744 (-1610612736) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2092 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2243 := Range.of_good g2092
theorem g2093 : Good true 334495744 (-1610612736) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2093 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2244 := Range.of_good g2093
theorem g2094 : Good true 334495744 (-1610612736) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2094 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2245 := Range.of_good g2094
theorem g2095 : Good true 334495744 (-1610612736) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2095 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2246 := Range.of_good g2095
theorem g2096 : Good true 334495744 (-1610612736) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2096 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2247 := Range.of_good g2096
theorem g2097 : Good true 334495744 (-1610612736) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2097 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2248 := Range.of_good g2097
theorem g2098 : Good true 334495744 (-1610612736) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2098 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2249 := Range.of_good g2098
theorem g2099 : Good true 334495744 (-1610612736) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2099 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2250 := Range.of_good g2099
theorem g2100 : Good true 334495744 (-1610612736) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2100 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2251 := Range.of_good g2100
def m2252 := Range.merge_y m2243 m2244
def m2253 := Range.merge_y m2252 m2245
def m2254 := Range.merge_y m2253 m2246
def m2255 := Range.merge_y m2254 m2247
def m2256 := Range.merge_y m2255 m2248
def m2257 := Range.merge_y m2256 m2249
def m2258 := Range.merge_y m2257 m2250
def m2259 := Range.merge_y m2258 m2251
theorem g2101 : Good true 334495744 (-536870912) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2101 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2260 := Range.of_good g2101
theorem g2102 : Good true 334495744 (-536870912) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2102 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2261 := Range.of_good g2102
theorem g2103 : Good true 334495744 (-536870912) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2103 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2262 := Range.of_good g2103
theorem g2104 : Good true 334495744 (-536870912) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2104 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2263 := Range.of_good g2104
theorem g2105 : Good true 334495744 (-536870912) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2105 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2264 := Range.of_good g2105
theorem g2106 : Good true 334495744 (-536870912) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2106 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2265 := Range.of_good g2106
theorem g2107 : Good true 334495744 (-536870912) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2107 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2266 := Range.of_good g2107
theorem g2108 : Good true 334495744 (-536870912) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2108 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2267 := Range.of_good g2108
theorem g2109 : Good true 334495744 (-536870912) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2109 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2268 := Range.of_good g2109
def m2269 := Range.merge_y m2260 m2261
def m2270 := Range.merge_y m2269 m2262
def m2271 := Range.merge_y m2270 m2263
def m2272 := Range.merge_y m2271 m2264
def m2273 := Range.merge_y m2272 m2265
def m2274 := Range.merge_y m2273 m2266
def m2275 := Range.merge_y m2274 m2267
def m2276 := Range.merge_y m2275 m2268
theorem g2110 : Good true 334495744 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2110 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2277 := Range.of_good g2110
theorem g2111 : Good true 334495744 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2111 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2278 := Range.of_good g2111
theorem g2112 : Good true 334495744 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2112 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2279 := Range.of_good g2112
theorem g2113 : Good true 334495744 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2113 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2280 := Range.of_good g2113
theorem g2114 : Good true 334495744 268435456 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2114 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2115 : Good true 334495744 805306368 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2115 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2281 : Good true 334495744 536870912 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2114 g2115
def m2282 := Range.of_good n2281
theorem g2116 : Good true 334495744 536870912 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2116 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2283 := Range.of_good g2116
theorem g2117 : Good true 334495744 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2117 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2284 := Range.of_good g2117
theorem g2118 : Good true 334495744 536870912 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2118 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2285 := Range.of_good g2118
theorem g2119 : Good true 334495744 536870912 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2119 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2286 := Range.of_good g2119
def m2287 := Range.merge_y m2277 m2278
def m2288 := Range.merge_y m2287 m2279
def m2289 := Range.merge_y m2288 m2280
def m2290 := Range.merge_y m2289 m2282
def m2291 := Range.merge_y m2290 m2283
def m2292 := Range.merge_y m2291 m2284
def m2293 := Range.merge_y m2292 m2285
def m2294 := Range.merge_y m2293 m2286
theorem g2120 : Good true 334495744 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2120 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2295 := Range.of_good g2120
theorem g2121 : Good true 334495744 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2121 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2296 := Range.of_good g2121
theorem g2122 : Good true 334495744 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2122 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2297 := Range.of_good g2122
theorem g2123 : Good true 334495744 1610612736 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2123 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2298 := Range.of_good g2123
theorem g2124 : Good true 231211008 1207959552 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2124 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2125 : Good true 231211008 1476395008 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2125 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2299 : Good true 231211008 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2124 g2125
theorem g2126 : Good true 437780480 1342177280 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2126 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2300 : Good true 334495744 1342177280 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2299 g2126
theorem g2127 : Good true 334495744 1342177280 1342177280 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2127 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2301 : Good true 334495744 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2127 n2300
theorem g2128 : Good true 179568640 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2128 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2129 : Good true 282853376 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2129 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2302 : Good true 231211008 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2128 g2129
theorem g2130 : Good true 231211008 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2130 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2303 : Good true 231211008 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2130 n2302
theorem g2131 : Good true 231211008 1744830464 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2131 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2304 : Good true 231211008 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2131 n2303
theorem g2132 : Good true 386138112 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2132 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2133 : Good true 489422848 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2133 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2305 : Good true 437780480 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2132 g2133
theorem g2134 : Good true 437780480 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2134 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2306 : Good true 437780480 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2134 n2305
theorem g2135 : Good true 437780480 1744830464 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2135 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2307 : Good true 437780480 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2135 n2306
theorem n2308 : Good true 334495744 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2304 n2307
theorem g2136 : Good true 153747456 2080374784 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2136 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2137 : Good true 205389824 2080374784 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2137 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2309 : Good true 179568640 2080374784 1811939328 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2136 g2137
theorem g2138 : Good true 179568640 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2138 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2310 : Good true 179568640 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2138 n2309
theorem g2139 : Good true 179568640 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2139 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2311 : Good true 179568640 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2139 n2310
theorem g2140 : Good true 282853376 2080374784 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2140 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2141 : Good true 282853376 2080374784 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2141 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2312 : Good true 282853376 2080374784 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2140 g2141
theorem g2142 : Good true 282853376 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2142 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2313 : Good true 282853376 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2142 n2312
theorem n2314 : Good true 231211008 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2311 n2313
theorem g2143 : Good true 153747456 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2143 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2144 : Good true 205389824 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2144 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2315 : Good true 179568640 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2143 g2144
theorem g2145 : Good true 179568640 1946157056 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2145 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2316 : Good true 179568640 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2145 n2315
theorem g2146 : Good true 153747456 2046820352 1946157056 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2146 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2147 : Good true 153747456 2113929216 1946157056 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2147 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2317 : Good true 153747456 2080374784 1946157056 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2146 g2147
theorem g2148 : Good true 205389824 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2148 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2318 : Good true 179568640 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2317 g2148
theorem g2149 : Good true 140836864 2046820352 2113929216 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2149 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2150 : Good true 166658048 2046820352 2113929216 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2150 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2319 : Good true 153747456 2046820352 2113929216 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2149 g2150
theorem g2151 : Good true 153747456 2046820352 2046820352 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2151 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2320 : Good true 153747456 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2151 n2319
theorem g2152 : Good true 140836864 2097152000 2113929216 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2152 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2153 : Good true 140836864 2130706432 2113929216 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2153 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2321 : Good true 140836864 2113929216 2113929216 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2152 g2153
theorem g2154 : Good true 166658048 2113929216 2113929216 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2154 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2322 : Good true 153747456 2113929216 2113929216 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2321 g2154
theorem g2155 : Good true 153747456 2113929216 2046820352 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2155 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2323 : Good true 153747456 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2155 n2322
theorem n2324 : Good true 153747456 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2320 n2323
theorem g2156 : Good true 192479232 2046820352 2113929216 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2156 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2157 : Good true 218300416 2046820352 2113929216 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2157 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2325 : Good true 205389824 2046820352 2113929216 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2156 g2157
theorem g2158 : Good true 205389824 2046820352 2046820352 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2158 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2326 : Good true 205389824 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2158 n2325
theorem g2159 : Good true 205389824 2113929216 2046820352 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2159 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2160 : Good true 205389824 2113929216 2113929216 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2160 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2327 : Good true 205389824 2113929216 2080374784 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2159 g2160
theorem n2328 : Good true 205389824 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2326 n2327
theorem n2329 : Good true 179568640 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2324 n2328
theorem n2330 : Good true 179568640 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2318 n2329
theorem n2331 : Good true 179568640 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2316 n2330
theorem g2161 : Good true 257032192 1912602624 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2161 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2162 : Good true 257032192 1979711488 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2162 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2332 : Good true 257032192 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2161 g2162
theorem g2163 : Good true 308674560 1912602624 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2163 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2164 : Good true 308674560 1979711488 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2164 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2333 : Good true 308674560 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2163 g2164
theorem n2334 : Good true 282853376 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2332 n2333
theorem g2165 : Good true 282853376 1946157056 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2165 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2335 : Good true 282853376 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2165 n2334
theorem g2166 : Good true 257032192 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2166 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2167 : Good true 308674560 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2167 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2336 : Good true 282853376 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2166 g2167
theorem g2168 : Good true 257032192 2046820352 2046820352 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2168 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2169 : Good true 257032192 2046820352 2113929216 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2169 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2337 : Good true 257032192 2046820352 2080374784 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2168 g2169
theorem g2170 : Good true 257032192 2113929216 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2170 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2338 : Good true 257032192 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2337 g2170
theorem g2171 : Good true 308674560 2046820352 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2171 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2172 : Good true 308674560 2113929216 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2172 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2339 : Good true 308674560 2080374784 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2171 g2172
theorem n2340 : Good true 282853376 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2338 n2339
theorem n2341 : Good true 282853376 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2336 n2340
theorem n2342 : Good true 282853376 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2335 n2341
theorem n2343 : Good true 231211008 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2331 n2342
theorem n2344 : Good true 231211008 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2314 n2343
theorem g2173 : Good true 231211008 1744830464 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2173 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2345 : Good true 231211008 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2173 n2344
theorem g2174 : Good true 386138112 1811939328 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2174 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2175 : Good true 386138112 1811939328 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2175 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2346 : Good true 386138112 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2174 g2175
theorem g2176 : Good true 386138112 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2176 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2347 : Good true 386138112 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2176 n2346
theorem g2177 : Good true 463601664 1811939328 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2177 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2178 : Good true 515244032 1811939328 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2178 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2348 : Good true 489422848 1811939328 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2177 g2178
theorem g2179 : Good true 463601664 1811939328 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2179 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2180 : Good true 515244032 1811939328 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2180 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2349 : Good true 489422848 1811939328 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2179 g2180
theorem n2350 : Good true 489422848 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2348 n2349
theorem g2181 : Good true 489422848 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2351 : Good true 489422848 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2181 n2350
theorem n2352 : Good true 437780480 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2347 n2351
theorem g2182 : Good true 437780480 1744830464 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2182 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2353 : Good true 437780480 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2182 n2352
theorem g2183 : Good true 386138112 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2183 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2184 : Good true 386138112 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2184 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2354 : Good true 386138112 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2183 g2184
theorem g2185 : Good true 489422848 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2185 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2186 : Good true 489422848 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2186 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2355 : Good true 489422848 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2185 g2186
theorem n2356 : Good true 437780480 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2354 n2355
theorem g2187 : Good true 360316928 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2187 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2188 : Good true 411959296 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2188 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2357 : Good true 386138112 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2187 g2188
theorem g2189 : Good true 360316928 1912602624 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2189 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2190 : Good true 360316928 1979711488 2080374784 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2190 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2358 : Good true 360316928 1946157056 2080374784 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2189 g2190
theorem g2191 : Good true 411959296 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2191 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2359 : Good true 386138112 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2358 g2191
theorem n2360 : Good true 386138112 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2357 n2359
theorem g2192 : Good true 360316928 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2192 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2193 : Good true 411959296 2080374784 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2193 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2361 : Good true 386138112 2080374784 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2192 g2193
theorem g2194 : Good true 360316928 2080374784 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2194 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2195 : Good true 411959296 2080374784 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2195 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2362 : Good true 386138112 2080374784 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2194 g2195
theorem n2363 : Good true 386138112 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2361 n2362
theorem n2364 : Good true 386138112 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2360 n2363
theorem g2196 : Good true 463601664 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2196 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2197 : Good true 515244032 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2197 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2365 : Good true 489422848 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2196 g2197
theorem g2198 : Good true 463601664 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2198 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2199 : Good true 515244032 1946157056 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2199 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2366 : Good true 489422848 1946157056 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2198 g2199
theorem n2367 : Good true 489422848 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2365 n2366
theorem g2200 : Good true 489422848 2080374784 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2200 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2201 : Good true 489422848 2080374784 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2201 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2368 : Good true 489422848 2080374784 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2200 g2201
theorem n2369 : Good true 489422848 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2367 n2368
theorem n2370 : Good true 437780480 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2364 n2369
theorem n2371 : Good true 437780480 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2356 n2370
theorem n2372 : Good true 437780480 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2353 n2371
theorem n2373 : Good true 334495744 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2345 n2372
theorem n2374 : Good true 334495744 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2308 n2373
theorem n2375 : Good true 334495744 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2301 n2374
def m2376 := Range.of_good n2375
theorem g2202 : Good true 179568640 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2202 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2203 : Good true 179568640 1543503872 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2203 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2377 : Good true 179568640 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2202 g2203
theorem g2204 : Good true 282853376 1476395008 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2204 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2378 : Good true 231211008 1476395008 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2377 g2204
theorem g2205 : Good true 231211008 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2205 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2379 : Good true 231211008 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2378 g2205
theorem g2206 : Good true 231211008 1207959552 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2206 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2380 : Good true 231211008 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2206 n2379
theorem g2207 : Good true 386138112 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2207 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2208 : Good true 386138112 1543503872 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2208 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2381 : Good true 386138112 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2207 g2208
theorem g2209 : Good true 489422848 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2209 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2210 : Good true 489422848 1543503872 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2210 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2382 : Good true 489422848 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2209 g2210
theorem n2383 : Good true 437780480 1476395008 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2381 n2382
theorem g2211 : Good true 437780480 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2211 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2384 : Good true 437780480 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2383 g2211
theorem g2212 : Good true 437780480 1207959552 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2212 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2385 : Good true 437780480 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2212 n2384
theorem n2386 : Good true 334495744 1342177280 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2380 n2385
theorem g2213 : Good true 334495744 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2213 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2387 : Good true 334495744 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2386 g2213
theorem g2214 : Good true 153747456 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2214 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2215 : Good true 205389824 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2215 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2388 : Good true 179568640 1811939328 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2214 g2215
theorem g2216 : Good true 179568640 1811939328 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2216 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2389 : Good true 179568640 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2388 g2216
theorem g2217 : Good true 179568640 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2217 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2390 : Good true 179568640 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2217 n2389
theorem g2218 : Good true 257032192 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2218 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2219 : Good true 308674560 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2219 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2391 : Good true 282853376 1811939328 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2218 g2219
theorem g2220 : Good true 282853376 1811939328 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2220 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2392 : Good true 282853376 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2220 n2391
theorem g2221 : Good true 282853376 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2221 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2393 : Good true 282853376 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2221 n2392
theorem n2394 : Good true 231211008 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2390 n2393
theorem g2222 : Good true 231211008 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2222 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2395 : Good true 231211008 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2394 g2222
theorem g2223 : Good true 153747456 1979711488 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2223 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2224 : Good true 153747456 1979711488 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2224 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2396 : Good true 153747456 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2223 g2224
theorem g2225 : Good true 153747456 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2225 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2397 : Good true 153747456 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2225 n2396
theorem g2226 : Good true 205389824 1979711488 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2226 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2227 : Good true 205389824 1979711488 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2227 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2398 : Good true 205389824 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2226 g2227
theorem g2228 : Good true 205389824 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2228 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2399 : Good true 205389824 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2228 n2398
theorem n2400 : Good true 179568640 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2397 n2399
theorem g2229 : Good true 192479232 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2229 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2230 : Good true 218300416 1979711488 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2230 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2401 : Good true 205389824 1979711488 2315255808 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2229 g2230
theorem g2231 : Good true 205389824 1979711488 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2231 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2402 : Good true 205389824 1979711488 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2401 g2231
theorem g2232 : Good true 205389824 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2232 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2403 : Good true 205389824 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2232 n2402
theorem g2233 : Good true 153747456 1946157056 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2233 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2404 : Good true 179568640 1946157056 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2233 n2403
theorem n2405 : Good true 179568640 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2400 n2404
theorem g2234 : Good true 140836864 2063597568 2164260864 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2234 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2235 : Good true 140836864 2063597568 2197815296 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2235 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2406 : Good true 140836864 2063597568 2181038080 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2234 g2235
theorem g2236 : Good true 140836864 2030043136 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2236 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2407 : Good true 140836864 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2236 n2406
theorem g2237 : Good true 166658048 2030043136 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2237 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2238 : Good true 166658048 2063597568 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2238 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2408 : Good true 166658048 2046820352 2181038080 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2237 g2238
theorem n2409 : Good true 153747456 2046820352 2181038080 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2407 n2408
theorem g2239 : Good true 134381568 2063597568 2264924160 6455296 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2239 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2240 : Good true 147292160 2063597568 2264924160 6455296 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2240 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2410 : Good true 140836864 2063597568 2264924160 12910592 16777216 16777216 :=
  good_split_t true _ _ _ _ _ _ 6455296 (by decide) g2239 g2240
theorem g2241 : Good true 140836864 2063597568 2231369728 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2241 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2411 : Good true 140836864 2063597568 2248146944 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2241 n2410
theorem g2242 : Good true 140836864 2030043136 2248146944 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2242 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2412 : Good true 140836864 2046820352 2248146944 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2242 n2411
theorem g2243 : Good true 166658048 2063597568 2231369728 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2243 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2244 : Good true 166658048 2063597568 2264924160 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2244 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2413 : Good true 166658048 2063597568 2248146944 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2243 g2244
theorem g2245 : Good true 166658048 2030043136 2248146944 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2245 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2414 : Good true 166658048 2046820352 2248146944 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2245 n2413
theorem n2415 : Good true 153747456 2046820352 2248146944 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2412 n2414
theorem n2416 : Good true 153747456 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2409 n2415
theorem g2246 : Good true 140836864 2097152000 2164260864 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2246 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2247 : Good true 140836864 2097152000 2197815296 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2247 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2417 : Good true 140836864 2097152000 2181038080 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2246 g2247
theorem g2248 : Good true 140836864 2130706432 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2248 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2418 : Good true 140836864 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) n2417 g2248
theorem g2249 : Good true 166658048 2097152000 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2249 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2250 : Good true 166658048 2130706432 2181038080 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2250 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2419 : Good true 166658048 2113929216 2181038080 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2249 g2250
theorem n2420 : Good true 153747456 2113929216 2181038080 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2418 n2419
theorem g2251 : Good true 134381568 2088763392 2264924160 6455296 8388608 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2251 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2252 : Good true 134381568 2105540608 2264924160 6455296 8388608 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2252 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2421 : Good true 134381568 2097152000 2264924160 6455296 16777216 16777216 :=
  good_split_x true _ _ _ _ _ _ 8388608 (by decide) g2251 g2252
theorem g2253 : Good true 147292160 2097152000 2264924160 6455296 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2253 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2422 : Good true 140836864 2097152000 2264924160 12910592 16777216 16777216 :=
  good_split_t true _ _ _ _ _ _ 6455296 (by decide) n2421 g2253
theorem g2254 : Good true 140836864 2097152000 2231369728 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2254 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2423 : Good true 140836864 2097152000 2248146944 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2254 n2422
theorem g2255 : Good true 134381568 2130706432 2264924160 6455296 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2255 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2256 : Good true 147292160 2130706432 2264924160 6455296 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2256 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2424 : Good true 140836864 2130706432 2264924160 12910592 16777216 16777216 :=
  good_split_t true _ _ _ _ _ _ 6455296 (by decide) g2255 g2256
theorem g2257 : Good true 140836864 2130706432 2231369728 12910592 16777216 16777216 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2257 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2425 : Good true 140836864 2130706432 2248146944 12910592 16777216 33554432 :=
  good_split_y true _ _ _ _ _ _ 16777216 (by decide) g2257 n2424
theorem n2426 : Good true 140836864 2113929216 2248146944 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) n2423 n2425
theorem g2258 : Good true 166658048 2097152000 2248146944 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2258 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2259 : Good true 166658048 2130706432 2248146944 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2259 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2427 : Good true 166658048 2113929216 2248146944 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2258 g2259
theorem n2428 : Good true 153747456 2113929216 2248146944 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2426 n2427
theorem n2429 : Good true 153747456 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2420 n2428
theorem n2430 : Good true 153747456 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2416 n2429
theorem g2260 : Good true 192479232 2046820352 2181038080 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2260 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2261 : Good true 218300416 2046820352 2181038080 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2261 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2431 : Good true 205389824 2046820352 2181038080 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2260 g2261
theorem g2262 : Good true 192479232 2046820352 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2262 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2263 : Good true 218300416 2046820352 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2263 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2432 : Good true 205389824 2046820352 2248146944 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2262 g2263
theorem n2433 : Good true 205389824 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2431 n2432
theorem g2264 : Good true 192479232 2113929216 2181038080 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2264 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2265 : Good true 218300416 2113929216 2181038080 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2265 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2434 : Good true 205389824 2113929216 2181038080 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2264 g2265
theorem g2266 : Good true 192479232 2113929216 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2266 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2267 : Good true 218300416 2113929216 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2267 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2435 : Good true 205389824 2113929216 2248146944 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2266 g2267
theorem n2436 : Good true 205389824 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2434 n2435
theorem n2437 : Good true 205389824 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2433 n2436
theorem n2438 : Good true 179568640 2080374784 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2430 n2437
theorem g2268 : Good true 166658048 2030043136 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2268 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2269 : Good true 166658048 2063597568 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2269 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2439 : Good true 166658048 2046820352 2315255808 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2268 g2269
theorem g2270 : Good true 140836864 2046820352 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2270 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2440 : Good true 153747456 2046820352 2315255808 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2270 n2439
theorem g2271 : Good true 153747456 2046820352 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2271 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2441 : Good true 153747456 2046820352 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2440 g2271
theorem g2272 : Good true 166658048 2097152000 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2272 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2273 : Good true 166658048 2130706432 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2273 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2442 : Good true 166658048 2113929216 2315255808 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2272 g2273
theorem g2274 : Good true 140836864 2113929216 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2274 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2443 : Good true 153747456 2113929216 2315255808 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2274 n2442
theorem g2275 : Good true 153747456 2113929216 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2275 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2444 : Good true 153747456 2113929216 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2443 g2275
theorem n2445 : Good true 153747456 2080374784 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2441 n2444
theorem g2276 : Good true 192479232 2030043136 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2276 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2277 : Good true 192479232 2063597568 2315255808 12910592 16777216 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2277 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2446 : Good true 192479232 2046820352 2315255808 12910592 33554432 33554432 :=
  good_split_x true _ _ _ _ _ _ 16777216 (by decide) g2276 g2277
theorem g2278 : Good true 218300416 2046820352 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2278 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2447 : Good true 205389824 2046820352 2315255808 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) n2446 g2278
theorem g2279 : Good true 205389824 2046820352 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2279 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2448 : Good true 205389824 2046820352 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2447 g2279
theorem g2280 : Good true 192479232 2113929216 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2280 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2281 : Good true 218300416 2113929216 2315255808 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2281 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2449 : Good true 205389824 2113929216 2315255808 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2280 g2281
theorem g2282 : Good true 205389824 2113929216 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2282 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2450 : Good true 205389824 2113929216 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) n2449 g2282
theorem n2451 : Good true 205389824 2080374784 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2448 n2450
theorem n2452 : Good true 179568640 2080374784 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2445 n2451
theorem n2453 : Good true 179568640 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2438 n2452
theorem n2454 : Good true 179568640 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2405 n2453
theorem g2283 : Good true 257032192 1979711488 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2283 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2284 : Good true 257032192 1979711488 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2284 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2455 : Good true 257032192 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2283 g2284
theorem g2285 : Good true 257032192 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2285 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2456 : Good true 257032192 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2285 n2455
theorem g2286 : Good true 308674560 1979711488 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2286 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2287 : Good true 308674560 1979711488 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2287 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2457 : Good true 308674560 1979711488 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2286 g2287
theorem g2288 : Good true 308674560 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2288 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2458 : Good true 308674560 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2288 n2457
theorem n2459 : Good true 282853376 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2456 n2458
theorem g2289 : Good true 257032192 1979711488 2315255808 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2289 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2290 : Good true 257032192 1979711488 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2290 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2460 : Good true 257032192 1979711488 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2289 g2290
theorem g2291 : Good true 257032192 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2291 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2461 : Good true 257032192 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2291 n2460
theorem g2292 : Good true 308674560 1912602624 2348810240 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2292 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2293 : Good true 308674560 1979711488 2348810240 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2293 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2462 : Good true 308674560 1946157056 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2292 g2293
theorem n2463 : Good true 282853376 1946157056 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2461 n2462
theorem n2464 : Good true 282853376 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2459 n2463
theorem g2294 : Good true 257032192 2046820352 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2294 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2295 : Good true 257032192 2046820352 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2295 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2465 : Good true 257032192 2046820352 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2294 g2295
theorem g2296 : Good true 257032192 2113929216 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2296 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2297 : Good true 257032192 2113929216 2248146944 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2297 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2466 : Good true 257032192 2113929216 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2296 g2297
theorem n2467 : Good true 257032192 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2465 n2466
theorem g2298 : Good true 308674560 2046820352 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2298 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2299 : Good true 308674560 2113929216 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2299 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2468 : Good true 308674560 2080374784 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2298 g2299
theorem n2469 : Good true 282853376 2080374784 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2467 n2468
theorem g2300 : Good true 257032192 2046820352 2315255808 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2300 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2301 : Good true 257032192 2046820352 2382364672 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2301 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2470 : Good true 257032192 2046820352 2348810240 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2300 g2301
theorem g2302 : Good true 257032192 2113929216 2348810240 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2302 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2471 : Good true 257032192 2080374784 2348810240 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2470 g2302
theorem g2303 : Good true 308674560 2080374784 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2303 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2472 : Good true 282853376 2080374784 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2471 g2303
theorem n2473 : Good true 282853376 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2469 n2472
theorem n2474 : Good true 282853376 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2464 n2473
theorem n2475 : Good true 231211008 2013265920 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2454 n2474
theorem g2304 : Good true 179568640 2080374784 2483027968 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2304 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2305 : Good true 179568640 2080374784 2617245696 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2305 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2476 : Good true 179568640 2080374784 2550136832 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2304 g2305
theorem g2306 : Good true 179568640 1946157056 2550136832 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2306 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2477 : Good true 179568640 2013265920 2550136832 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2306 n2476
theorem g2307 : Good true 282853376 2013265920 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2307 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2478 : Good true 231211008 2013265920 2550136832 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2477 g2307
theorem n2479 : Good true 231211008 2013265920 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2475 n2478
theorem n2480 : Good true 231211008 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2395 n2479
theorem g2308 : Good true 386138112 1677721600 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2308 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2309 : Good true 386138112 1677721600 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2309 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2481 : Good true 386138112 1677721600 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2308 g2309
theorem g2310 : Good true 360316928 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2310 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2311 : Good true 411959296 1811939328 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2311 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2482 : Good true 386138112 1811939328 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2310 g2311
theorem g2312 : Good true 386138112 1811939328 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2312 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2483 : Good true 386138112 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2312 n2482
theorem n2484 : Good true 386138112 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2481 n2483
theorem g2313 : Good true 489422848 1677721600 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2313 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2314 : Good true 489422848 1677721600 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2314 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2485 : Good true 489422848 1677721600 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2313 g2314
theorem g2315 : Good true 463601664 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2315 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2316 : Good true 515244032 1811939328 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2316 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2486 : Good true 489422848 1811939328 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2315 g2316
theorem g2317 : Good true 489422848 1811939328 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2317 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2487 : Good true 489422848 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2486 g2317
theorem n2488 : Good true 489422848 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2485 n2487
theorem n2489 : Good true 437780480 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2484 n2488
theorem g2318 : Good true 386138112 1744830464 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2318 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2319 : Good true 489422848 1744830464 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2319 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2490 : Good true 437780480 1744830464 2550136832 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2318 g2319
theorem n2491 : Good true 437780480 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2489 n2490
theorem g2320 : Good true 360316928 1912602624 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2320 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2321 : Good true 360316928 1979711488 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2321 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2492 : Good true 360316928 1946157056 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) g2320 g2321
theorem g2322 : Good true 411959296 1946157056 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2322 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2493 : Good true 386138112 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2492 g2322
theorem g2323 : Good true 360316928 1946157056 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2323 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2324 : Good true 411959296 1946157056 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2324 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2494 : Good true 386138112 1946157056 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2323 g2324
theorem n2495 : Good true 386138112 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2493 n2494
theorem g2325 : Good true 360316928 2080374784 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2325 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2326 : Good true 411959296 2080374784 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2326 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2496 : Good true 386138112 2080374784 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2325 g2326
theorem g2327 : Good true 386138112 2080374784 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2327 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2497 : Good true 386138112 2080374784 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2496 g2327
theorem n2498 : Good true 386138112 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2495 n2497
theorem g2328 : Good true 463601664 1946157056 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2328 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2329 : Good true 515244032 1946157056 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2329 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2499 : Good true 489422848 1946157056 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2328 g2329
theorem g2330 : Good true 489422848 1946157056 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2330 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2500 : Good true 489422848 1946157056 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2499 g2330
theorem g2331 : Good true 489422848 2080374784 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2331 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2501 : Good true 489422848 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2500 g2331
theorem n2502 : Good true 437780480 2013265920 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2498 n2501
theorem g2332 : Good true 386138112 2013265920 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2332 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2333 : Good true 489422848 2013265920 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2333 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2503 : Good true 437780480 2013265920 2550136832 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2332 g2333
theorem n2504 : Good true 437780480 2013265920 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2502 n2503
theorem n2505 : Good true 437780480 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2491 n2504
theorem n2506 : Good true 334495744 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2480 n2505
theorem g2334 : Good true 334495744 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2334 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2507 : Good true 334495744 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2506 g2334
theorem n2508 : Good true 334495744 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2387 n2507
def m2509 := Range.of_good n2508
theorem g2335 : Good true 334495744 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2335 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2510 := Range.of_good g2335
theorem g2336 : Good true 334495744 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2336 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2511 := Range.of_good g2336
theorem g2337 : Good true 334495744 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2337 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2512 := Range.of_good g2337
def m2513 := Range.merge_y m2295 m2296
def m2514 := Range.merge_y m2513 m2297
def m2515 := Range.merge_y m2514 m2298
def m2516 := Range.merge_y m2515 m2376
def m2517 := Range.merge_y m2516 m2509
def m2518 := Range.merge_y m2517 m2510
def m2519 := Range.merge_y m2518 m2511
def m2520 := Range.merge_y m2519 m2512
theorem g2338 : Good true 334495744 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2338 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2521 := Range.of_good g2338
theorem g2339 : Good true 334495744 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2339 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2522 := Range.of_good g2339
theorem g2340 : Good true 334495744 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2340 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2523 := Range.of_good g2340
theorem g2341 : Good true 334495744 2415919104 268435456 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2341 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2342 : Good true 334495744 2415919104 805306368 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2342 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2524 : Good true 334495744 2415919104 536870912 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2341 g2342
theorem g2343 : Good true 334495744 2952790016 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2343 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2525 : Good true 334495744 2684354560 536870912 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2524 g2343
def m2526 := Range.of_good n2525
theorem g2344 : Good true 231211008 2281701376 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2344 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2345 : Good true 231211008 2281701376 1476395008 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2345 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2527 : Good true 231211008 2281701376 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2344 g2345
theorem g2346 : Good true 231211008 2550136832 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2346 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2528 : Good true 231211008 2415919104 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2527 g2346
theorem g2347 : Good true 437780480 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2347 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2529 : Good true 334495744 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2528 g2347
theorem g2348 : Good true 179568640 2281701376 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2348 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2349 : Good true 282853376 2281701376 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2349 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2530 : Good true 231211008 2281701376 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2348 g2349
theorem g2350 : Good true 153747456 2214592512 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2350 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2351 : Good true 205389824 2214592512 2080374784 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2351 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2531 : Good true 179568640 2214592512 2080374784 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2350 g2351
theorem g2352 : Good true 179568640 2214592512 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2352 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2532 : Good true 179568640 2214592512 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2352 n2531
theorem g2353 : Good true 179568640 2348810240 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2353 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2533 : Good true 179568640 2281701376 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2532 g2353
theorem g2354 : Good true 282853376 2281701376 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2354 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2534 : Good true 231211008 2281701376 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2533 g2354
theorem n2535 : Good true 231211008 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2530 n2534
theorem g2355 : Good true 231211008 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2355 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2536 : Good true 231211008 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2535 g2355
theorem g2356 : Good true 437780480 2281701376 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2356 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2357 : Good true 437780480 2281701376 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2357 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2537 : Good true 437780480 2281701376 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2356 g2357
theorem g2358 : Good true 437780480 2550136832 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2358 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2538 : Good true 437780480 2415919104 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2537 g2358
theorem n2539 : Good true 334495744 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2536 n2538
theorem n2540 : Good true 334495744 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2529 n2539
theorem g2359 : Good true 334495744 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2359 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2541 : Good true 334495744 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2540 g2359
def m2542 := Range.of_good n2541
theorem g2360 : Good true 140836864 2181038080 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2360 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2361 : Good true 166658048 2181038080 2248146944 12910592 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2361 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2543 : Good true 153747456 2181038080 2248146944 25821184 33554432 33554432 :=
  good_split_t true _ _ _ _ _ _ 12910592 (by decide) g2360 g2361
theorem g2362 : Good true 153747456 2181038080 2181038080 25821184 33554432 33554432 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2362 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2544 : Good true 153747456 2181038080 2214592512 25821184 33554432 67108864 :=
  good_split_y true _ _ _ _ _ _ 33554432 (by decide) g2362 n2543
theorem g2363 : Good true 153747456 2248146944 2214592512 25821184 33554432 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2363 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2545 : Good true 153747456 2214592512 2214592512 25821184 67108864 67108864 :=
  good_split_x true _ _ _ _ _ _ 33554432 (by decide) n2544 g2363
theorem g2364 : Good true 205389824 2214592512 2214592512 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2364 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2546 : Good true 179568640 2214592512 2214592512 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) n2545 g2364
theorem g2365 : Good true 153747456 2214592512 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2365 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2366 : Good true 205389824 2214592512 2348810240 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2366 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2547 : Good true 179568640 2214592512 2348810240 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2365 g2366
theorem n2548 : Good true 179568640 2214592512 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2546 n2547
theorem g2367 : Good true 179568640 2348810240 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2367 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2549 : Good true 179568640 2281701376 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2548 g2367
theorem g2368 : Good true 282853376 2214592512 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2368 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2369 : Good true 282853376 2214592512 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2369 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2550 : Good true 282853376 2214592512 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2368 g2369
theorem g2370 : Good true 282853376 2348810240 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2370 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2551 : Good true 282853376 2281701376 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2550 g2370
theorem n2552 : Good true 231211008 2281701376 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2549 n2551
theorem g2371 : Good true 231211008 2281701376 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2371 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2553 : Good true 231211008 2281701376 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2552 g2371
theorem g2372 : Good true 231211008 2550136832 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2372 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2554 : Good true 231211008 2415919104 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2553 g2372
theorem g2373 : Good true 437780480 2281701376 2281701376 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2373 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2374 : Good true 437780480 2281701376 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2374 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2555 : Good true 437780480 2281701376 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2373 g2374
theorem g2375 : Good true 437780480 2550136832 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2375 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2556 : Good true 437780480 2415919104 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2555 g2375
theorem n2557 : Good true 334495744 2415919104 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2554 n2556
theorem g2376 : Good true 334495744 2415919104 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2376 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2558 : Good true 334495744 2415919104 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2557 g2376
theorem g2377 : Good true 334495744 2952790016 2684354560 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2377 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2559 : Good true 334495744 2684354560 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2558 g2377
def m2560 := Range.of_good n2559
theorem g2378 : Good true 334495744 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2378 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2561 := Range.of_good g2378
theorem g2379 : Good true 334495744 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2379 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2562 := Range.of_good g2379
theorem g2380 : Good true 334495744 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2380 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2563 := Range.of_good g2380
def m2564 := Range.merge_y m2521 m2522
def m2565 := Range.merge_y m2564 m2523
def m2566 := Range.merge_y m2565 m2526
def m2567 := Range.merge_y m2566 m2542
def m2568 := Range.merge_y m2567 m2560
def m2569 := Range.merge_y m2568 m2561
def m2570 := Range.merge_y m2569 m2562
def m2571 := Range.merge_y m2570 m2563
theorem g2381 : Good true 334495744 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2381 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2572 := Range.of_good g2381
theorem g2382 : Good true 334495744 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2382 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2573 := Range.of_good g2382
theorem g2383 : Good true 334495744 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2383 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2574 := Range.of_good g2383
theorem g2384 : Good true 334495744 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2384 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2575 := Range.of_good g2384
theorem g2385 : Good true 334495744 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2385 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2576 := Range.of_good g2385
theorem g2386 : Good true 334495744 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2386 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2577 := Range.of_good g2386
theorem g2387 : Good true 334495744 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2387 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2578 := Range.of_good g2387
theorem g2388 : Good true 334495744 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2388 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2579 := Range.of_good g2388
theorem g2389 : Good true 334495744 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2389 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2580 := Range.of_good g2389
def m2581 := Range.merge_y m2572 m2573
def m2582 := Range.merge_y m2581 m2574
def m2583 := Range.merge_y m2582 m2575
def m2584 := Range.merge_y m2583 m2576
def m2585 := Range.merge_y m2584 m2577
def m2586 := Range.merge_y m2585 m2578
def m2587 := Range.merge_y m2586 m2579
def m2588 := Range.merge_y m2587 m2580
theorem g2390 : Good true 334495744 4831838208 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2390 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2589 := Range.of_good g2390
theorem g2391 : Good true 334495744 4831838208 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2391 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2590 := Range.of_good g2391
theorem g2392 : Good true 334495744 4831838208 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2392 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2591 := Range.of_good g2392
theorem g2393 : Good true 334495744 4831838208 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2393 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2592 := Range.of_good g2393
theorem g2394 : Good true 334495744 4831838208 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2394 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2593 := Range.of_good g2394
theorem g2395 : Good true 334495744 4831838208 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2395 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2594 := Range.of_good g2395
theorem g2396 : Good true 334495744 4831838208 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2396 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2595 := Range.of_good g2396
theorem g2397 : Good true 334495744 4831838208 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2397 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2596 := Range.of_good g2397
theorem g2398 : Good true 334495744 4831838208 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2398 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2597 := Range.of_good g2398
def m2598 := Range.merge_y m2589 m2590
def m2599 := Range.merge_y m2598 m2591
def m2600 := Range.merge_y m2599 m2592
def m2601 := Range.merge_y m2600 m2593
def m2602 := Range.merge_y m2601 m2594
def m2603 := Range.merge_y m2602 m2595
def m2604 := Range.merge_y m2603 m2596
def m2605 := Range.merge_y m2604 m2597
theorem g2399 : Good true 334495744 5905580032 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2399 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2606 := Range.of_good g2399
theorem g2400 : Good true 334495744 5905580032 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2400 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2607 := Range.of_good g2400
theorem g2401 : Good true 334495744 5905580032 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2401 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2608 := Range.of_good g2401
theorem g2402 : Good true 334495744 5905580032 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2402 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2609 := Range.of_good g2402
theorem g2403 : Good true 334495744 5905580032 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2403 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2610 := Range.of_good g2403
theorem g2404 : Good true 334495744 5905580032 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2404 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2611 := Range.of_good g2404
theorem g2405 : Good true 334495744 5905580032 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2405 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2612 := Range.of_good g2405
theorem g2406 : Good true 334495744 5905580032 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2406 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2613 := Range.of_good g2406
theorem g2407 : Good true 334495744 5905580032 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2407 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2614 := Range.of_good g2407
def m2615 := Range.merge_y m2606 m2607
def m2616 := Range.merge_y m2615 m2608
def m2617 := Range.merge_y m2616 m2609
def m2618 := Range.merge_y m2617 m2610
def m2619 := Range.merge_y m2618 m2611
def m2620 := Range.merge_y m2619 m2612
def m2621 := Range.merge_y m2620 m2613
def m2622 := Range.merge_y m2621 m2614
def m2623 := Range.merge_x m2242 m2259
def m2624 := Range.merge_x m2623 m2276
def m2625 := Range.merge_x m2624 m2294
def m2626 := Range.merge_x m2625 m2520
def m2627 := Range.merge_x m2626 m2571
def m2628 := Range.merge_x m2627 m2588
def m2629 := Range.merge_x m2628 m2605
def m2630 := Range.merge_x m2629 m2622
theorem g2408 : Good true 747634688 (-2684354560) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2408 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2631 := Range.of_good g2408
theorem g2409 : Good true 747634688 (-2684354560) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2409 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2632 := Range.of_good g2409
theorem g2410 : Good true 747634688 (-2684354560) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2410 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2633 := Range.of_good g2410
theorem g2411 : Good true 747634688 (-2684354560) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2411 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2634 := Range.of_good g2411
theorem g2412 : Good true 747634688 (-2684354560) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2412 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2635 := Range.of_good g2412
theorem g2413 : Good true 747634688 (-2684354560) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2413 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2636 := Range.of_good g2413
theorem g2414 : Good true 747634688 (-2684354560) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2414 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2637 := Range.of_good g2414
theorem g2415 : Good true 747634688 (-2684354560) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2415 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2638 := Range.of_good g2415
theorem g2416 : Good true 747634688 (-2684354560) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2416 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2639 := Range.of_good g2416
def m2640 := Range.merge_y m2631 m2632
def m2641 := Range.merge_y m2640 m2633
def m2642 := Range.merge_y m2641 m2634
def m2643 := Range.merge_y m2642 m2635
def m2644 := Range.merge_y m2643 m2636
def m2645 := Range.merge_y m2644 m2637
def m2646 := Range.merge_y m2645 m2638
def m2647 := Range.merge_y m2646 m2639
theorem g2417 : Good true 747634688 (-1610612736) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2417 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2648 := Range.of_good g2417
theorem g2418 : Good true 747634688 (-1610612736) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2418 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2649 := Range.of_good g2418
theorem g2419 : Good true 747634688 (-1610612736) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2419 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2650 := Range.of_good g2419
theorem g2420 : Good true 747634688 (-1610612736) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2420 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2651 := Range.of_good g2420
theorem g2421 : Good true 747634688 (-1610612736) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2421 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2652 := Range.of_good g2421
theorem g2422 : Good true 747634688 (-1610612736) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2422 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2653 := Range.of_good g2422
theorem g2423 : Good true 747634688 (-1610612736) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2423 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2654 := Range.of_good g2423
theorem g2424 : Good true 747634688 (-1610612736) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2424 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2655 := Range.of_good g2424
theorem g2425 : Good true 747634688 (-1610612736) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2425 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2656 := Range.of_good g2425
def m2657 := Range.merge_y m2648 m2649
def m2658 := Range.merge_y m2657 m2650
def m2659 := Range.merge_y m2658 m2651
def m2660 := Range.merge_y m2659 m2652
def m2661 := Range.merge_y m2660 m2653
def m2662 := Range.merge_y m2661 m2654
def m2663 := Range.merge_y m2662 m2655
def m2664 := Range.merge_y m2663 m2656
theorem g2426 : Good true 747634688 (-536870912) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2426 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2665 := Range.of_good g2426
theorem g2427 : Good true 747634688 (-536870912) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2427 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2666 := Range.of_good g2427
theorem g2428 : Good true 747634688 (-536870912) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2428 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2667 := Range.of_good g2428
theorem g2429 : Good true 747634688 (-536870912) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2429 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2668 := Range.of_good g2429
theorem g2430 : Good true 747634688 (-536870912) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2430 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2669 := Range.of_good g2430
theorem g2431 : Good true 747634688 (-536870912) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2431 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2670 := Range.of_good g2431
theorem g2432 : Good true 747634688 (-536870912) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2432 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2671 := Range.of_good g2432
theorem g2433 : Good true 747634688 (-536870912) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2433 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2672 := Range.of_good g2433
theorem g2434 : Good true 747634688 (-536870912) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2434 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2673 := Range.of_good g2434
def m2674 := Range.merge_y m2665 m2666
def m2675 := Range.merge_y m2674 m2667
def m2676 := Range.merge_y m2675 m2668
def m2677 := Range.merge_y m2676 m2669
def m2678 := Range.merge_y m2677 m2670
def m2679 := Range.merge_y m2678 m2671
def m2680 := Range.merge_y m2679 m2672
def m2681 := Range.merge_y m2680 m2673
theorem g2435 : Good true 747634688 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2435 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2682 := Range.of_good g2435
theorem g2436 : Good true 747634688 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2436 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2683 := Range.of_good g2436
theorem g2437 : Good true 747634688 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2437 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2684 := Range.of_good g2437
theorem g2438 : Good true 747634688 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2438 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2685 := Range.of_good g2438
theorem g2439 : Good true 747634688 268435456 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2439 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2440 : Good true 747634688 805306368 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2440 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2686 : Good true 747634688 536870912 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2439 g2440
def m2687 := Range.of_good n2686
theorem g2441 : Good true 747634688 536870912 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2441 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2688 := Range.of_good g2441
theorem g2442 : Good true 747634688 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2442 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2689 := Range.of_good g2442
theorem g2443 : Good true 747634688 536870912 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2443 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2690 := Range.of_good g2443
theorem g2444 : Good true 747634688 536870912 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2444 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2691 := Range.of_good g2444
def m2692 := Range.merge_y m2682 m2683
def m2693 := Range.merge_y m2692 m2684
def m2694 := Range.merge_y m2693 m2685
def m2695 := Range.merge_y m2694 m2687
def m2696 := Range.merge_y m2695 m2688
def m2697 := Range.merge_y m2696 m2689
def m2698 := Range.merge_y m2697 m2690
def m2699 := Range.merge_y m2698 m2691
theorem g2445 : Good true 747634688 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2445 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2700 := Range.of_good g2445
theorem g2446 : Good true 747634688 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2446 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2701 := Range.of_good g2446
theorem g2447 : Good true 747634688 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2447 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2702 := Range.of_good g2447
theorem g2448 : Good true 747634688 1610612736 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2448 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2703 := Range.of_good g2448
theorem g2449 : Good true 644349952 1207959552 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2449 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2450 : Good true 644349952 1476395008 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2450 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2704 : Good true 644349952 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2449 g2450
theorem g2451 : Good true 799277056 1476395008 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2451 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2452 : Good true 902561792 1476395008 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2452 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2705 : Good true 850919424 1476395008 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2451 g2452
theorem g2453 : Good true 850919424 1476395008 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2453 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2706 : Good true 850919424 1476395008 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2453 n2705
theorem g2454 : Good true 850919424 1207959552 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2454 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2707 : Good true 850919424 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2454 n2706
theorem n2708 : Good true 747634688 1342177280 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2704 n2707
theorem g2455 : Good true 747634688 1342177280 1342177280 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2455 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2709 : Good true 747634688 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2455 n2708
theorem g2456 : Good true 592707584 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2456 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2457 : Good true 695992320 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2457 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2710 : Good true 644349952 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2456 g2457
theorem g2458 : Good true 644349952 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2458 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2711 : Good true 644349952 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2458 n2710
theorem g2459 : Good true 644349952 1744830464 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2459 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2712 : Good true 644349952 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2459 n2711
theorem g2460 : Good true 799277056 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2460 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2461 : Good true 902561792 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2461 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2713 : Good true 850919424 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2460 g2461
theorem g2462 : Good true 850919424 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2462 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2714 : Good true 850919424 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2462 n2713
theorem g2463 : Good true 799277056 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2463 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2464 : Good true 902561792 2013265920 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2464 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2715 : Good true 850919424 2013265920 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2463 g2464
theorem g2465 : Good true 850919424 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2465 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2716 : Good true 850919424 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2465 n2715
theorem n2717 : Good true 850919424 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2714 n2716
theorem n2718 : Good true 747634688 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2712 n2717
theorem g2466 : Good true 566886400 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2466 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2467 : Good true 618528768 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2467 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2719 : Good true 592707584 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2466 g2467
theorem g2468 : Good true 592707584 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2468 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2720 : Good true 592707584 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2468 n2719
theorem g2469 : Good true 592707584 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2469 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2721 : Good true 592707584 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2469 n2720
theorem g2470 : Good true 670171136 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2470 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2471 : Good true 721813504 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2471 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2722 : Good true 695992320 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2470 g2471
theorem g2472 : Good true 695992320 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2472 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2723 : Good true 695992320 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2472 n2722
theorem g2473 : Good true 695992320 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2473 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2724 : Good true 695992320 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2473 n2723
theorem n2725 : Good true 644349952 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2721 n2724
theorem g2474 : Good true 592707584 1677721600 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2474 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2475 : Good true 592707584 1677721600 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2475 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2726 : Good true 592707584 1677721600 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2474 g2475
theorem g2476 : Good true 592707584 1811939328 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2476 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2477 : Good true 592707584 1811939328 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2477 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2727 : Good true 592707584 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2476 g2477
theorem n2728 : Good true 592707584 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2726 n2727
theorem g2478 : Good true 695992320 1677721600 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2478 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2479 : Good true 695992320 1677721600 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2479 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2729 : Good true 695992320 1677721600 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2478 g2479
theorem g2480 : Good true 695992320 1811939328 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2480 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2481 : Good true 695992320 1811939328 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2481 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2730 : Good true 695992320 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2480 g2481
theorem n2731 : Good true 695992320 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2729 n2730
theorem n2732 : Good true 644349952 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2728 n2731
theorem n2733 : Good true 644349952 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2725 n2732
theorem g2482 : Good true 592707584 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2482 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2483 : Good true 592707584 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2483 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2734 : Good true 592707584 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2482 g2483
theorem g2484 : Good true 592707584 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2484 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2735 : Good true 592707584 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2734 g2484
theorem g2485 : Good true 695992320 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2485 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2486 : Good true 695992320 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2486 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2736 : Good true 695992320 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2485 g2486
theorem g2487 : Good true 695992320 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2487 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2737 : Good true 695992320 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2736 g2487
theorem n2738 : Good true 644349952 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2735 n2737
theorem g2488 : Good true 566886400 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2488 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2489 : Good true 618528768 1946157056 1946157056 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2489 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2739 : Good true 592707584 1946157056 1946157056 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2488 g2489
theorem g2490 : Good true 592707584 1946157056 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2490 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2740 : Good true 592707584 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) n2739 g2490
theorem g2491 : Good true 592707584 2080374784 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2491 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2741 : Good true 592707584 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2740 g2491
theorem g2492 : Good true 695992320 1946157056 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2492 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2493 : Good true 695992320 1946157056 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2493 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2742 : Good true 695992320 1946157056 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2492 g2493
theorem g2494 : Good true 695992320 2080374784 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2494 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2743 : Good true 695992320 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2742 g2494
theorem n2744 : Good true 644349952 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2741 n2743
theorem n2745 : Good true 644349952 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2738 n2744
theorem n2746 : Good true 644349952 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2733 n2745
theorem g2495 : Good true 799277056 1677721600 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2495 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2496 : Good true 799277056 1677721600 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2496 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2747 : Good true 799277056 1677721600 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2495 g2496
theorem g2497 : Good true 773455872 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2497 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2498 : Good true 825098240 1811939328 1811939328 25821184 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2498 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2748 : Good true 799277056 1811939328 1811939328 51642368 67108864 67108864 :=
  good_split_t true _ _ _ _ _ _ 25821184 (by decide) g2497 g2498
theorem g2499 : Good true 799277056 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2499 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2749 : Good true 799277056 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2499 n2748
theorem n2750 : Good true 799277056 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2747 n2749
theorem g2500 : Good true 902561792 1677721600 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2500 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2501 : Good true 902561792 1677721600 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2501 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2751 : Good true 902561792 1677721600 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2500 g2501
theorem g2502 : Good true 902561792 1811939328 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2502 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2503 : Good true 902561792 1811939328 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2503 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2752 : Good true 902561792 1811939328 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2502 g2503
theorem n2753 : Good true 902561792 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2751 n2752
theorem n2754 : Good true 850919424 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2750 n2753
theorem g2504 : Good true 799277056 1677721600 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2504 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2505 : Good true 799277056 1677721600 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2505 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2755 : Good true 799277056 1677721600 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2504 g2505
theorem g2506 : Good true 799277056 1811939328 1946157056 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2506 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2507 : Good true 799277056 1811939328 2080374784 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2507 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2756 : Good true 799277056 1811939328 2013265920 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2506 g2507
theorem n2757 : Good true 799277056 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2755 n2756
theorem g2508 : Good true 902561792 1677721600 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2508 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2509 : Good true 902561792 1811939328 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2509 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2758 : Good true 902561792 1744830464 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2508 g2509
theorem n2759 : Good true 850919424 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2757 n2758
theorem n2760 : Good true 850919424 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2754 n2759
theorem g2510 : Good true 799277056 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2510 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2511 : Good true 799277056 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2511 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2761 : Good true 799277056 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2510 g2511
theorem g2512 : Good true 799277056 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2512 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2762 : Good true 799277056 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2761 g2512
theorem g2513 : Good true 902561792 1946157056 1677721600 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2513 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2514 : Good true 902561792 1946157056 1811939328 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2514 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2763 : Good true 902561792 1946157056 1744830464 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2513 g2514
theorem g2515 : Good true 902561792 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2515 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2764 : Good true 902561792 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2763 g2515
theorem n2765 : Good true 850919424 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2762 n2764
theorem g2516 : Good true 799277056 1946157056 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2516 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2517 : Good true 799277056 2080374784 2013265920 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2517 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2766 : Good true 799277056 2013265920 2013265920 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2516 g2517
theorem g2518 : Good true 902561792 2013265920 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2518 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2767 : Good true 850919424 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2766 g2518
theorem n2768 : Good true 850919424 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2765 n2767
theorem n2769 : Good true 850919424 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2760 n2768
theorem n2770 : Good true 747634688 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2746 n2769
theorem n2771 : Good true 747634688 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2718 n2770
theorem n2772 : Good true 747634688 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2709 n2771
def m2773 := Range.of_good n2772
theorem g2519 : Good true 592707584 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2519 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2520 : Good true 592707584 1543503872 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2520 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2774 : Good true 592707584 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2519 g2520
theorem g2521 : Good true 695992320 1409286144 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2521 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2522 : Good true 695992320 1543503872 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2522 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2775 : Good true 695992320 1476395008 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2521 g2522
theorem n2776 : Good true 644349952 1476395008 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2774 n2775
theorem g2523 : Good true 592707584 1409286144 2550136832 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2523 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2524 : Good true 592707584 1543503872 2550136832 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2524 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2777 : Good true 592707584 1476395008 2550136832 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2523 g2524
theorem g2525 : Good true 695992320 1476395008 2550136832 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2525 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2778 : Good true 644349952 1476395008 2550136832 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2777 g2525
theorem n2779 : Good true 644349952 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2776 n2778
theorem g2526 : Good true 644349952 1207959552 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2526 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2780 : Good true 644349952 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2526 n2779
theorem g2527 : Good true 850919424 1207959552 2281701376 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2527 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2528 : Good true 850919424 1207959552 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2528 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2781 : Good true 850919424 1207959552 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2527 g2528
theorem g2529 : Good true 799277056 1476395008 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2529 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2530 : Good true 902561792 1476395008 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2530 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2782 : Good true 850919424 1476395008 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2529 g2530
theorem g2531 : Good true 850919424 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2531 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2783 : Good true 850919424 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2782 g2531
theorem n2784 : Good true 850919424 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2781 n2783
theorem n2785 : Good true 747634688 1342177280 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2780 n2784
theorem g2532 : Good true 747634688 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2532 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2786 : Good true 747634688 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2785 g2532
theorem g2533 : Good true 592707584 1677721600 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2533 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2534 : Good true 592707584 1677721600 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2534 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2787 : Good true 592707584 1677721600 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2533 g2534
theorem g2535 : Good true 592707584 1811939328 2214592512 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2535 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2536 : Good true 592707584 1811939328 2348810240 51642368 67108864 67108864 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2536 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2788 : Good true 592707584 1811939328 2281701376 51642368 67108864 134217728 :=
  good_split_y true _ _ _ _ _ _ 67108864 (by decide) g2535 g2536
theorem n2789 : Good true 592707584 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) n2787 n2788
theorem g2537 : Good true 695992320 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2537 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2538 : Good true 695992320 1811939328 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2538 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2790 : Good true 695992320 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2537 g2538
theorem n2791 : Good true 644349952 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2789 n2790
theorem g2539 : Good true 644349952 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2539 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2792 : Good true 644349952 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2791 g2539
theorem g2540 : Good true 592707584 1946157056 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2540 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2541 : Good true 592707584 2080374784 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2541 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2793 : Good true 592707584 2013265920 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2540 g2541
theorem g2542 : Good true 695992320 2013265920 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2542 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2794 : Good true 644349952 2013265920 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2793 g2542
theorem g2543 : Good true 644349952 2013265920 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2543 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2795 : Good true 644349952 2013265920 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2794 g2543
theorem n2796 : Good true 644349952 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2792 n2795
theorem g2544 : Good true 799277056 1677721600 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2544 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2545 : Good true 799277056 1811939328 2281701376 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2545 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2797 : Good true 799277056 1744830464 2281701376 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2544 g2545
theorem g2546 : Good true 902561792 1744830464 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2546 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2798 : Good true 850919424 1744830464 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n2797 g2546
theorem g2547 : Good true 850919424 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2547 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2799 : Good true 850919424 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2798 g2547
theorem g2548 : Good true 850919424 2013265920 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2548 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2800 : Good true 850919424 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2799 g2548
theorem n2801 : Good true 747634688 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2796 n2800
theorem g2549 : Good true 747634688 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2549 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2802 : Good true 747634688 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2801 g2549
theorem n2803 : Good true 747634688 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2786 n2802
def m2804 := Range.of_good n2803
theorem g2550 : Good true 747634688 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2550 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2805 := Range.of_good g2550
theorem g2551 : Good true 747634688 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2551 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2806 := Range.of_good g2551
theorem g2552 : Good true 747634688 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2552 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2807 := Range.of_good g2552
def m2808 := Range.merge_y m2700 m2701
def m2809 := Range.merge_y m2808 m2702
def m2810 := Range.merge_y m2809 m2703
def m2811 := Range.merge_y m2810 m2773
def m2812 := Range.merge_y m2811 m2804
def m2813 := Range.merge_y m2812 m2805
def m2814 := Range.merge_y m2813 m2806
def m2815 := Range.merge_y m2814 m2807
theorem g2553 : Good true 747634688 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2553 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2816 := Range.of_good g2553
theorem g2554 : Good true 747634688 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2554 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2817 := Range.of_good g2554
theorem g2555 : Good true 747634688 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2555 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2818 := Range.of_good g2555
theorem g2556 : Good true 747634688 2684354560 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2556 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2819 := Range.of_good g2556
theorem g2557 : Good true 644349952 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2557 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2558 : Good true 850919424 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2558 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2820 : Good true 747634688 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2557 g2558
theorem g2559 : Good true 644349952 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2559 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2560 : Good true 850919424 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2560 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2821 : Good true 747634688 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2559 g2560
theorem n2822 : Good true 747634688 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2820 n2821
theorem g2561 : Good true 747634688 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2561 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2823 : Good true 747634688 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2822 g2561
def m2824 := Range.of_good n2823
theorem g2562 : Good true 747634688 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2562 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2825 := Range.of_good g2562
theorem g2563 : Good true 747634688 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2563 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2826 := Range.of_good g2563
theorem g2564 : Good true 747634688 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2564 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2827 := Range.of_good g2564
theorem g2565 : Good true 747634688 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2565 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2828 := Range.of_good g2565
def m2829 := Range.merge_y m2816 m2817
def m2830 := Range.merge_y m2829 m2818
def m2831 := Range.merge_y m2830 m2819
def m2832 := Range.merge_y m2831 m2824
def m2833 := Range.merge_y m2832 m2825
def m2834 := Range.merge_y m2833 m2826
def m2835 := Range.merge_y m2834 m2827
def m2836 := Range.merge_y m2835 m2828
theorem g2566 : Good true 747634688 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2566 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2837 := Range.of_good g2566
theorem g2567 : Good true 747634688 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2567 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2838 := Range.of_good g2567
theorem g2568 : Good true 747634688 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2568 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2839 := Range.of_good g2568
theorem g2569 : Good true 747634688 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2569 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2840 := Range.of_good g2569
theorem g2570 : Good true 747634688 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2570 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2841 := Range.of_good g2570
theorem g2571 : Good true 747634688 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2571 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2842 := Range.of_good g2571
theorem g2572 : Good true 747634688 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2572 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2843 := Range.of_good g2572
theorem g2573 : Good true 747634688 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2573 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2844 := Range.of_good g2573
theorem g2574 : Good true 747634688 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2574 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2845 := Range.of_good g2574
def m2846 := Range.merge_y m2837 m2838
def m2847 := Range.merge_y m2846 m2839
def m2848 := Range.merge_y m2847 m2840
def m2849 := Range.merge_y m2848 m2841
def m2850 := Range.merge_y m2849 m2842
def m2851 := Range.merge_y m2850 m2843
def m2852 := Range.merge_y m2851 m2844
def m2853 := Range.merge_y m2852 m2845
theorem g2575 : Good true 747634688 4831838208 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2575 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2854 := Range.of_good g2575
theorem g2576 : Good true 747634688 4831838208 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2576 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2855 := Range.of_good g2576
theorem g2577 : Good true 747634688 4831838208 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2577 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2856 := Range.of_good g2577
theorem g2578 : Good true 747634688 4831838208 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2578 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2857 := Range.of_good g2578
theorem g2579 : Good true 747634688 4831838208 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2579 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2858 := Range.of_good g2579
theorem g2580 : Good true 747634688 4831838208 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2580 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2859 := Range.of_good g2580
theorem g2581 : Good true 747634688 4831838208 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2581 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2860 := Range.of_good g2581
theorem g2582 : Good true 747634688 4831838208 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2582 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2861 := Range.of_good g2582
theorem g2583 : Good true 747634688 4831838208 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2583 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2862 := Range.of_good g2583
def m2863 := Range.merge_y m2854 m2855
def m2864 := Range.merge_y m2863 m2856
def m2865 := Range.merge_y m2864 m2857
def m2866 := Range.merge_y m2865 m2858
def m2867 := Range.merge_y m2866 m2859
def m2868 := Range.merge_y m2867 m2860
def m2869 := Range.merge_y m2868 m2861
def m2870 := Range.merge_y m2869 m2862
theorem g2584 : Good true 747634688 5905580032 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2584 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2871 := Range.of_good g2584
theorem g2585 : Good true 747634688 5905580032 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2585 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2872 := Range.of_good g2585
theorem g2586 : Good true 747634688 5905580032 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2586 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2873 := Range.of_good g2586
theorem g2587 : Good true 747634688 5905580032 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2587 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2874 := Range.of_good g2587
theorem g2588 : Good true 747634688 5905580032 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2588 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2875 := Range.of_good g2588
theorem g2589 : Good true 747634688 5905580032 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2589 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2876 := Range.of_good g2589
theorem g2590 : Good true 747634688 5905580032 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2590 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2877 := Range.of_good g2590
theorem g2591 : Good true 747634688 5905580032 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2591 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2878 := Range.of_good g2591
theorem g2592 : Good true 747634688 5905580032 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2592 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2879 := Range.of_good g2592
def m2880 := Range.merge_y m2871 m2872
def m2881 := Range.merge_y m2880 m2873
def m2882 := Range.merge_y m2881 m2874
def m2883 := Range.merge_y m2882 m2875
def m2884 := Range.merge_y m2883 m2876
def m2885 := Range.merge_y m2884 m2877
def m2886 := Range.merge_y m2885 m2878
def m2887 := Range.merge_y m2886 m2879
def m2888 := Range.merge_x m2647 m2664
def m2889 := Range.merge_x m2888 m2681
def m2890 := Range.merge_x m2889 m2699
def m2891 := Range.merge_x m2890 m2815
def m2892 := Range.merge_x m2891 m2836
def m2893 := Range.merge_x m2892 m2853
def m2894 := Range.merge_x m2893 m2870
def m2895 := Range.merge_x m2894 m2887
theorem g2593 : Good true 1160773632 (-2684354560) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2593 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2896 := Range.of_good g2593
theorem g2594 : Good true 1160773632 (-2684354560) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2594 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2897 := Range.of_good g2594
theorem g2595 : Good true 1160773632 (-2684354560) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2595 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2898 := Range.of_good g2595
theorem g2596 : Good true 1160773632 (-2684354560) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2596 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2899 := Range.of_good g2596
theorem g2597 : Good true 1160773632 (-2684354560) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2597 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2900 := Range.of_good g2597
theorem g2598 : Good true 1160773632 (-2684354560) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2598 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2901 := Range.of_good g2598
theorem g2599 : Good true 1160773632 (-2684354560) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2599 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2902 := Range.of_good g2599
theorem g2600 : Good true 1160773632 (-2684354560) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2600 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2903 := Range.of_good g2600
theorem g2601 : Good true 1160773632 (-2684354560) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2601 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2904 := Range.of_good g2601
def m2905 := Range.merge_y m2896 m2897
def m2906 := Range.merge_y m2905 m2898
def m2907 := Range.merge_y m2906 m2899
def m2908 := Range.merge_y m2907 m2900
def m2909 := Range.merge_y m2908 m2901
def m2910 := Range.merge_y m2909 m2902
def m2911 := Range.merge_y m2910 m2903
def m2912 := Range.merge_y m2911 m2904
theorem g2602 : Good true 1160773632 (-1610612736) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2602 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2913 := Range.of_good g2602
theorem g2603 : Good true 1160773632 (-1610612736) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2603 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2914 := Range.of_good g2603
theorem g2604 : Good true 1160773632 (-1610612736) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2604 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2915 := Range.of_good g2604
theorem g2605 : Good true 1160773632 (-1610612736) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2605 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2916 := Range.of_good g2605
theorem g2606 : Good true 1160773632 (-1610612736) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2606 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2917 := Range.of_good g2606
theorem g2607 : Good true 1160773632 (-1610612736) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2607 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2918 := Range.of_good g2607
theorem g2608 : Good true 1160773632 (-1610612736) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2608 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2919 := Range.of_good g2608
theorem g2609 : Good true 1160773632 (-1610612736) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2609 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2920 := Range.of_good g2609
theorem g2610 : Good true 1160773632 (-1610612736) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2610 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2921 := Range.of_good g2610
def m2922 := Range.merge_y m2913 m2914
def m2923 := Range.merge_y m2922 m2915
def m2924 := Range.merge_y m2923 m2916
def m2925 := Range.merge_y m2924 m2917
def m2926 := Range.merge_y m2925 m2918
def m2927 := Range.merge_y m2926 m2919
def m2928 := Range.merge_y m2927 m2920
def m2929 := Range.merge_y m2928 m2921
theorem g2611 : Good true 1160773632 (-536870912) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2611 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2930 := Range.of_good g2611
theorem g2612 : Good true 1160773632 (-536870912) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2612 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2931 := Range.of_good g2612
theorem g2613 : Good true 1160773632 (-536870912) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2613 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2932 := Range.of_good g2613
theorem g2614 : Good true 1160773632 (-536870912) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2614 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2933 := Range.of_good g2614
theorem g2615 : Good true 1160773632 (-536870912) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2615 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2934 := Range.of_good g2615
theorem g2616 : Good true 1160773632 (-536870912) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2616 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2935 := Range.of_good g2616
theorem g2617 : Good true 1160773632 (-536870912) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2617 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2936 := Range.of_good g2617
theorem g2618 : Good true 1160773632 (-536870912) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2618 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2937 := Range.of_good g2618
theorem g2619 : Good true 1160773632 (-536870912) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2619 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2938 := Range.of_good g2619
def m2939 := Range.merge_y m2930 m2931
def m2940 := Range.merge_y m2939 m2932
def m2941 := Range.merge_y m2940 m2933
def m2942 := Range.merge_y m2941 m2934
def m2943 := Range.merge_y m2942 m2935
def m2944 := Range.merge_y m2943 m2936
def m2945 := Range.merge_y m2944 m2937
def m2946 := Range.merge_y m2945 m2938
theorem g2620 : Good true 1160773632 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2620 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2947 := Range.of_good g2620
theorem g2621 : Good true 1160773632 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2621 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2948 := Range.of_good g2621
theorem g2622 : Good true 1160773632 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2622 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2949 := Range.of_good g2622
theorem g2623 : Good true 1160773632 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2623 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2950 := Range.of_good g2623
theorem g2624 : Good true 1057488896 805306368 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2624 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2625 : Good true 1264058368 805306368 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2625 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2951 : Good true 1160773632 805306368 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2624 g2625
theorem g2626 : Good true 1160773632 805306368 1342177280 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2626 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2952 : Good true 1160773632 805306368 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2626 n2951
theorem g2627 : Good true 1160773632 268435456 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2627 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2953 : Good true 1160773632 536870912 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2627 n2952
def m2954 := Range.of_good n2953
theorem g2628 : Good true 1212416000 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2628 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2629 : Good true 1315700736 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2629 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2955 : Good true 1264058368 939524096 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2628 g2629
theorem g2630 : Good true 1264058368 939524096 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2630 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2956 : Good true 1264058368 939524096 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2955 g2630
theorem g2631 : Good true 1264058368 671088640 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2631 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2957 : Good true 1264058368 805306368 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2631 n2956
theorem g2632 : Good true 1057488896 805306368 2415919104 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2632 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2958 : Good true 1160773632 805306368 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2632 n2957
theorem g2633 : Good true 1160773632 805306368 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2633 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2959 : Good true 1160773632 805306368 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2958 g2633
theorem g2634 : Good true 1160773632 268435456 2684354560 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2634 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2960 : Good true 1160773632 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2634 n2959
def m2961 := Range.of_good n2960
theorem g2635 : Good true 1160773632 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2635 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2962 := Range.of_good g2635
theorem g2636 : Good true 1160773632 268435456 4831838208 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2636 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2637 : Good true 1160773632 805306368 4831838208 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2637 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2963 : Good true 1160773632 536870912 4831838208 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2636 g2637
def m2964 := Range.of_good n2963
theorem g2638 : Good true 1057488896 671088640 6174015488 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2638 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2639 : Good true 1057488896 939524096 6174015488 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2639 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2965 : Good true 1057488896 805306368 6174015488 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2638 g2639
theorem g2640 : Good true 1264058368 671088640 6039797760 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2640 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2641 : Good true 1264058368 671088640 6308233216 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2641 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2966 : Good true 1264058368 671088640 6174015488 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2640 g2641
theorem g2642 : Good true 1264058368 939524096 6174015488 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2642 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2967 : Good true 1264058368 805306368 6174015488 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2966 g2642
theorem n2968 : Good true 1160773632 805306368 6174015488 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2965 n2967
theorem g2643 : Good true 1160773632 805306368 5637144576 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2643 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2969 : Good true 1160773632 805306368 5905580032 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2643 n2968
theorem g2644 : Good true 1160773632 268435456 5905580032 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2644 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2970 : Good true 1160773632 536870912 5905580032 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2644 n2969
def m2971 := Range.of_good n2970
def m2972 := Range.merge_y m2947 m2948
def m2973 := Range.merge_y m2972 m2949
def m2974 := Range.merge_y m2973 m2950
def m2975 := Range.merge_y m2974 m2954
def m2976 := Range.merge_y m2975 m2961
def m2977 := Range.merge_y m2976 m2962
def m2978 := Range.merge_y m2977 m2964
def m2979 := Range.merge_y m2978 m2971
theorem g2645 : Good true 1160773632 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2645 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2980 := Range.of_good g2645
theorem g2646 : Good true 1160773632 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2646 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2981 := Range.of_good g2646
theorem g2647 : Good true 1160773632 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2647 (by decide) (by decide) (by decide) (by decide) (by decide)
def m2982 := Range.of_good g2647
theorem g2648 : Good true 1264058368 1744830464 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2648 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2649 : Good true 1264058368 2013265920 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2649 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2983 : Good true 1264058368 1879048192 805306368 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2648 g2649
theorem g2650 : Good true 1057488896 1879048192 805306368 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2650 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2984 : Good true 1160773632 1879048192 805306368 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2650 n2983
theorem g2651 : Good true 1160773632 1879048192 268435456 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2651 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2985 : Good true 1160773632 1879048192 536870912 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2651 n2984
theorem g2652 : Good true 1160773632 1342177280 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2652 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2986 : Good true 1160773632 1610612736 536870912 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2652 n2985
def m2987 := Range.of_good n2986
theorem g2653 : Good true 1057488896 1342177280 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2653 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2654 : Good true 1264058368 1342177280 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2654 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2988 : Good true 1160773632 1342177280 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2653 g2654
theorem g2655 : Good true 1005846528 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2655 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2656 : Good true 1109131264 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2656 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2989 : Good true 1057488896 1476395008 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2655 g2656
theorem g2657 : Good true 1005846528 1476395008 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2657 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2658 : Good true 1109131264 1476395008 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2658 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2990 : Good true 1057488896 1476395008 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2657 g2658
theorem n2991 : Good true 1057488896 1476395008 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2989 n2990
theorem g2659 : Good true 1057488896 1207959552 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2659 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2992 : Good true 1057488896 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2659 n2991
theorem g2660 : Good true 1212416000 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2660 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2661 : Good true 1315700736 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2661 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2993 : Good true 1264058368 1476395008 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2660 g2661
theorem g2662 : Good true 1264058368 1476395008 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2662 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2994 : Good true 1264058368 1476395008 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n2993 g2662
theorem g2663 : Good true 1264058368 1207959552 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2663 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2995 : Good true 1264058368 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2663 n2994
theorem n2996 : Good true 1160773632 1342177280 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n2992 n2995
theorem n2997 : Good true 1160773632 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n2988 n2996
theorem g2664 : Good true 1005846528 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2664 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2665 : Good true 1109131264 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2665 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2998 : Good true 1057488896 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2664 g2665
theorem g2666 : Good true 1057488896 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2666 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n2999 : Good true 1057488896 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2666 n2998
theorem g2667 : Good true 1057488896 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2667 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2668 : Good true 1057488896 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2668 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3000 : Good true 1057488896 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2667 g2668
theorem n3001 : Good true 1057488896 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n2999 n3000
theorem g2669 : Good true 1212416000 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2669 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2670 : Good true 1315700736 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2670 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3002 : Good true 1264058368 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2669 g2670
theorem g2671 : Good true 1264058368 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2671 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3003 : Good true 1264058368 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2671 n3002
theorem g2672 : Good true 1264058368 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2672 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2673 : Good true 1264058368 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2673 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3004 : Good true 1264058368 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2672 g2673
theorem n3005 : Good true 1264058368 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3003 n3004
theorem n3006 : Good true 1160773632 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3001 n3005
theorem g2674 : Good true 1005846528 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2674 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2675 : Good true 1005846528 1811939328 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2675 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3007 : Good true 1005846528 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2674 g2675
theorem g2676 : Good true 1109131264 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2676 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2677 : Good true 1109131264 1811939328 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2677 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3008 : Good true 1109131264 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2676 g2677
theorem n3009 : Good true 1057488896 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n3007 n3008
theorem g2678 : Good true 1005846528 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2678 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2679 : Good true 1109131264 1744830464 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2679 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3010 : Good true 1057488896 1744830464 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2678 g2679
theorem n3011 : Good true 1057488896 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3009 n3010
theorem g2680 : Good true 1005846528 1946157056 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2680 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2681 : Good true 1005846528 2080374784 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2681 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3012 : Good true 1005846528 2013265920 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2680 g2681
theorem g2682 : Good true 1109131264 2013265920 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2682 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3013 : Good true 1057488896 2013265920 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n3012 g2682
theorem g2683 : Good true 1005846528 2013265920 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2683 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2684 : Good true 1109131264 2013265920 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2684 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3014 : Good true 1057488896 2013265920 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2683 g2684
theorem n3015 : Good true 1057488896 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3013 n3014
theorem n3016 : Good true 1057488896 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3011 n3015
theorem g2685 : Good true 1212416000 1677721600 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2685 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2686 : Good true 1212416000 1811939328 1744830464 51642368 67108864 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2686 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3017 : Good true 1212416000 1744830464 1744830464 51642368 134217728 134217728 :=
  good_split_x true _ _ _ _ _ _ 67108864 (by decide) g2685 g2686
theorem g2687 : Good true 1315700736 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2687 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3018 : Good true 1264058368 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) n3017 g2687
theorem g2688 : Good true 1264058368 1744830464 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2688 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3019 : Good true 1264058368 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3018 g2688
theorem g2689 : Good true 1264058368 2013265920 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2689 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2690 : Good true 1264058368 2013265920 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2690 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3020 : Good true 1264058368 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2689 g2690
theorem n3021 : Good true 1264058368 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3019 n3020
theorem n3022 : Good true 1160773632 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3016 n3021
theorem n3023 : Good true 1160773632 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3006 n3022
theorem n3024 : Good true 1160773632 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n2997 n3023
def m3025 := Range.of_good n3024
theorem g2691 : Good true 1005846528 1207959552 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2691 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2692 : Good true 1109131264 1207959552 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2692 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3026 : Good true 1057488896 1207959552 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2691 g2692
theorem g2693 : Good true 1057488896 1207959552 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2693 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3027 : Good true 1057488896 1207959552 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3026 g2693
theorem g2694 : Good true 1057488896 1476395008 2281701376 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2694 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2695 : Good true 1057488896 1476395008 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2695 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3028 : Good true 1057488896 1476395008 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2694 g2695
theorem n3029 : Good true 1057488896 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3027 n3028
theorem g2696 : Good true 1264058368 1207959552 2281701376 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2696 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2697 : Good true 1264058368 1207959552 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2697 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3030 : Good true 1264058368 1207959552 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2696 g2697
theorem g2698 : Good true 1264058368 1476395008 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2698 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3031 : Good true 1264058368 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3030 g2698
theorem n3032 : Good true 1160773632 1342177280 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3029 n3031
theorem g2699 : Good true 1160773632 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2699 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3033 : Good true 1160773632 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3032 g2699
theorem g2700 : Good true 1057488896 1744830464 2281701376 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2700 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2701 : Good true 1057488896 1744830464 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2701 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3034 : Good true 1057488896 1744830464 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2700 g2701
theorem g2702 : Good true 1057488896 2013265920 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2702 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3035 : Good true 1057488896 1879048192 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3034 g2702
theorem g2703 : Good true 1264058368 1879048192 2415919104 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2703 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3036 : Good true 1160773632 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3035 g2703
theorem g2704 : Good true 1160773632 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2704 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3037 : Good true 1160773632 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3036 g2704
theorem n3038 : Good true 1160773632 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3033 n3037
def m3039 := Range.of_good n3038
theorem g2705 : Good true 1160773632 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2705 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3040 := Range.of_good g2705
theorem g2706 : Good true 1160773632 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2706 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3041 := Range.of_good g2706
theorem g2707 : Good true 1160773632 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2707 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3042 := Range.of_good g2707
def m3043 := Range.merge_y m2980 m2981
def m3044 := Range.merge_y m3043 m2982
def m3045 := Range.merge_y m3044 m2987
def m3046 := Range.merge_y m3045 m3025
def m3047 := Range.merge_y m3046 m3039
def m3048 := Range.merge_y m3047 m3040
def m3049 := Range.merge_y m3048 m3041
def m3050 := Range.merge_y m3049 m3042
theorem g2708 : Good true 1160773632 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2708 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3051 := Range.of_good g2708
theorem g2709 : Good true 1160773632 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2709 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3052 := Range.of_good g2709
theorem g2710 : Good true 1160773632 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2710 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3053 := Range.of_good g2710
theorem g2711 : Good true 1160773632 2415919104 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2711 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2712 : Good true 1160773632 2952790016 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2712 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3054 : Good true 1160773632 2684354560 536870912 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2711 g2712
def m3055 := Range.of_good n3054
theorem g2713 : Good true 1057488896 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2713 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2714 : Good true 1264058368 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2714 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3056 : Good true 1160773632 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2713 g2714
theorem g2715 : Good true 1057488896 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2715 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2716 : Good true 1264058368 2415919104 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2716 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3057 : Good true 1160773632 2415919104 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2715 g2716
theorem n3058 : Good true 1160773632 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3056 n3057
theorem g2717 : Good true 1160773632 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2717 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3059 : Good true 1160773632 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3058 g2717
def m3060 := Range.of_good n3059
theorem g2718 : Good true 1160773632 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2718 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3061 := Range.of_good g2718
theorem g2719 : Good true 1160773632 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2719 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3062 := Range.of_good g2719
theorem g2720 : Good true 1160773632 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2720 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3063 := Range.of_good g2720
theorem g2721 : Good true 1160773632 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2721 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3064 := Range.of_good g2721
def m3065 := Range.merge_y m3051 m3052
def m3066 := Range.merge_y m3065 m3053
def m3067 := Range.merge_y m3066 m3055
def m3068 := Range.merge_y m3067 m3060
def m3069 := Range.merge_y m3068 m3061
def m3070 := Range.merge_y m3069 m3062
def m3071 := Range.merge_y m3070 m3063
def m3072 := Range.merge_y m3071 m3064
theorem g2722 : Good true 1160773632 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2722 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3073 := Range.of_good g2722
theorem g2723 : Good true 1160773632 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2723 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3074 := Range.of_good g2723
theorem g2724 : Good true 1160773632 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2724 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3075 := Range.of_good g2724
theorem g2725 : Good true 1160773632 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2725 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3076 := Range.of_good g2725
theorem g2726 : Good true 1160773632 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2726 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3077 := Range.of_good g2726
theorem g2727 : Good true 1160773632 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2727 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3078 := Range.of_good g2727
theorem g2728 : Good true 1160773632 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2728 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3079 := Range.of_good g2728
theorem g2729 : Good true 1160773632 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2729 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3080 := Range.of_good g2729
theorem g2730 : Good true 1160773632 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2730 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3081 := Range.of_good g2730
def m3082 := Range.merge_y m3073 m3074
def m3083 := Range.merge_y m3082 m3075
def m3084 := Range.merge_y m3083 m3076
def m3085 := Range.merge_y m3084 m3077
def m3086 := Range.merge_y m3085 m3078
def m3087 := Range.merge_y m3086 m3079
def m3088 := Range.merge_y m3087 m3080
def m3089 := Range.merge_y m3088 m3081
theorem g2731 : Good true 1160773632 4831838208 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2731 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3090 := Range.of_good g2731
theorem g2732 : Good true 1160773632 4831838208 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2732 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3091 := Range.of_good g2732
theorem g2733 : Good true 1160773632 4831838208 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2733 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3092 := Range.of_good g2733
theorem g2734 : Good true 1160773632 4831838208 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2734 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3093 := Range.of_good g2734
theorem g2735 : Good true 1160773632 4831838208 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2735 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3094 := Range.of_good g2735
theorem g2736 : Good true 1160773632 4831838208 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2736 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3095 := Range.of_good g2736
theorem g2737 : Good true 1160773632 4831838208 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2737 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3096 := Range.of_good g2737
theorem g2738 : Good true 1160773632 4831838208 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2738 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3097 := Range.of_good g2738
theorem g2739 : Good true 1160773632 4831838208 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2739 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3098 := Range.of_good g2739
def m3099 := Range.merge_y m3090 m3091
def m3100 := Range.merge_y m3099 m3092
def m3101 := Range.merge_y m3100 m3093
def m3102 := Range.merge_y m3101 m3094
def m3103 := Range.merge_y m3102 m3095
def m3104 := Range.merge_y m3103 m3096
def m3105 := Range.merge_y m3104 m3097
def m3106 := Range.merge_y m3105 m3098
theorem g2740 : Good true 1160773632 5905580032 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2740 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3107 := Range.of_good g2740
theorem g2741 : Good true 1160773632 5905580032 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2741 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3108 := Range.of_good g2741
theorem g2742 : Good true 1160773632 5905580032 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2742 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3109 := Range.of_good g2742
theorem g2743 : Good true 1160773632 5905580032 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2743 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3110 := Range.of_good g2743
theorem g2744 : Good true 1160773632 5905580032 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2744 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3111 := Range.of_good g2744
theorem g2745 : Good true 1160773632 5905580032 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2745 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3112 := Range.of_good g2745
theorem g2746 : Good true 1160773632 5905580032 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2746 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3113 := Range.of_good g2746
theorem g2747 : Good true 1160773632 5905580032 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2747 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3114 := Range.of_good g2747
theorem g2748 : Good true 1160773632 5905580032 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2748 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3115 := Range.of_good g2748
def m3116 := Range.merge_y m3107 m3108
def m3117 := Range.merge_y m3116 m3109
def m3118 := Range.merge_y m3117 m3110
def m3119 := Range.merge_y m3118 m3111
def m3120 := Range.merge_y m3119 m3112
def m3121 := Range.merge_y m3120 m3113
def m3122 := Range.merge_y m3121 m3114
def m3123 := Range.merge_y m3122 m3115
def m3124 := Range.merge_x m2912 m2929
def m3125 := Range.merge_x m3124 m2946
def m3126 := Range.merge_x m3125 m2979
def m3127 := Range.merge_x m3126 m3050
def m3128 := Range.merge_x m3127 m3072
def m3129 := Range.merge_x m3128 m3089
def m3130 := Range.merge_x m3129 m3106
def m3131 := Range.merge_x m3130 m3123
theorem g2749 : Good true 1573912576 (-2684354560) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2749 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3132 := Range.of_good g2749
theorem g2750 : Good true 1573912576 (-2684354560) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2750 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3133 := Range.of_good g2750
theorem g2751 : Good true 1573912576 (-2684354560) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2751 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3134 := Range.of_good g2751
theorem g2752 : Good true 1573912576 (-2684354560) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2752 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3135 := Range.of_good g2752
theorem g2753 : Good true 1573912576 (-2684354560) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2753 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3136 := Range.of_good g2753
theorem g2754 : Good true 1573912576 (-2684354560) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2754 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3137 := Range.of_good g2754
theorem g2755 : Good true 1573912576 (-2684354560) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2755 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3138 := Range.of_good g2755
theorem g2756 : Good true 1573912576 (-2684354560) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2756 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3139 := Range.of_good g2756
theorem g2757 : Good true 1573912576 (-2684354560) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2757 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3140 := Range.of_good g2757
def m3141 := Range.merge_y m3132 m3133
def m3142 := Range.merge_y m3141 m3134
def m3143 := Range.merge_y m3142 m3135
def m3144 := Range.merge_y m3143 m3136
def m3145 := Range.merge_y m3144 m3137
def m3146 := Range.merge_y m3145 m3138
def m3147 := Range.merge_y m3146 m3139
def m3148 := Range.merge_y m3147 m3140
theorem g2758 : Good true 1573912576 (-1610612736) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2758 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3149 := Range.of_good g2758
theorem g2759 : Good true 1573912576 (-1610612736) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2759 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3150 := Range.of_good g2759
theorem g2760 : Good true 1573912576 (-1610612736) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2760 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3151 := Range.of_good g2760
theorem g2761 : Good true 1573912576 (-1610612736) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2761 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3152 := Range.of_good g2761
theorem g2762 : Good true 1573912576 (-1610612736) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2762 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3153 := Range.of_good g2762
theorem g2763 : Good true 1573912576 (-1610612736) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2763 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3154 := Range.of_good g2763
theorem g2764 : Good true 1573912576 (-1610612736) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2764 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3155 := Range.of_good g2764
theorem g2765 : Good true 1573912576 (-1610612736) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2765 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3156 := Range.of_good g2765
theorem g2766 : Good true 1573912576 (-1610612736) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2766 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3157 := Range.of_good g2766
def m3158 := Range.merge_y m3149 m3150
def m3159 := Range.merge_y m3158 m3151
def m3160 := Range.merge_y m3159 m3152
def m3161 := Range.merge_y m3160 m3153
def m3162 := Range.merge_y m3161 m3154
def m3163 := Range.merge_y m3162 m3155
def m3164 := Range.merge_y m3163 m3156
def m3165 := Range.merge_y m3164 m3157
theorem g2767 : Good true 1573912576 (-536870912) (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2767 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3166 := Range.of_good g2767
theorem g2768 : Good true 1573912576 (-536870912) (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2768 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3167 := Range.of_good g2768
theorem g2769 : Good true 1573912576 (-536870912) (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2769 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3168 := Range.of_good g2769
theorem g2770 : Good true 1573912576 (-536870912) 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2770 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3169 := Range.of_good g2770
theorem g2771 : Good true 1573912576 (-536870912) 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2771 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3170 := Range.of_good g2771
theorem g2772 : Good true 1573912576 (-536870912) 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2772 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3171 := Range.of_good g2772
theorem g2773 : Good true 1573912576 (-536870912) 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2773 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3172 := Range.of_good g2773
theorem g2774 : Good true 1573912576 (-536870912) 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2774 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3173 := Range.of_good g2774
theorem g2775 : Good true 1573912576 (-536870912) 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2775 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3174 := Range.of_good g2775
def m3175 := Range.merge_y m3166 m3167
def m3176 := Range.merge_y m3175 m3168
def m3177 := Range.merge_y m3176 m3169
def m3178 := Range.merge_y m3177 m3170
def m3179 := Range.merge_y m3178 m3171
def m3180 := Range.merge_y m3179 m3172
def m3181 := Range.merge_y m3180 m3173
def m3182 := Range.merge_y m3181 m3174
theorem g2776 : Good true 1573912576 536870912 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2776 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3183 := Range.of_good g2776
theorem g2777 : Good true 1573912576 536870912 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2777 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3184 := Range.of_good g2777
theorem g2778 : Good true 1573912576 536870912 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2778 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3185 := Range.of_good g2778
theorem g2779 : Good true 1573912576 536870912 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2779 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3186 := Range.of_good g2779
theorem g2780 : Good true 1625554944 939524096 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2780 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2781 : Good true 1728839680 939524096 2013265920 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2781 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3187 : Good true 1677197312 939524096 2013265920 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2780 g2781
theorem g2782 : Good true 1677197312 939524096 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2782 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3188 : Good true 1677197312 939524096 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2782 n3187
theorem g2783 : Good true 1677197312 671088640 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2783 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3189 : Good true 1677197312 805306368 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2783 n3188
theorem g2784 : Good true 1470627840 805306368 1879048192 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2784 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3190 : Good true 1573912576 805306368 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2784 n3189
theorem g2785 : Good true 1573912576 805306368 1342177280 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2785 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3191 : Good true 1573912576 805306368 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2785 n3190
theorem g2786 : Good true 1573912576 268435456 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2786 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3192 : Good true 1573912576 536870912 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2786 n3191
def m3193 := Range.of_good n3192
theorem g2787 : Good true 1418985472 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2787 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2788 : Good true 1522270208 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2788 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3194 : Good true 1470627840 939524096 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2787 g2788
theorem g2789 : Good true 1470627840 939524096 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2789 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3195 : Good true 1470627840 939524096 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3194 g2789
theorem g2790 : Good true 1470627840 671088640 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2790 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3196 : Good true 1470627840 805306368 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2790 n3195
theorem g2791 : Good true 1625554944 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2791 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2792 : Good true 1728839680 939524096 2281701376 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2792 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3197 : Good true 1677197312 939524096 2281701376 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2791 g2792
theorem g2793 : Good true 1677197312 939524096 2550136832 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2793 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3198 : Good true 1677197312 939524096 2415919104 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3197 g2793
theorem g2794 : Good true 1677197312 671088640 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2794 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3199 : Good true 1677197312 805306368 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2794 n3198
theorem n3200 : Good true 1573912576 805306368 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3196 n3199
theorem g2795 : Good true 1573912576 805306368 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2795 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3201 : Good true 1573912576 805306368 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3200 g2795
theorem g2796 : Good true 1573912576 268435456 2684354560 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2796 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3202 : Good true 1573912576 536870912 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2796 n3201
def m3203 := Range.of_good n3202
theorem g2797 : Good true 1573912576 536870912 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2797 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3204 := Range.of_good g2797
theorem g2798 : Good true 1573912576 268435456 4563402752 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2798 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2799 : Good true 1573912576 268435456 5100273664 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2799 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3205 : Good true 1573912576 268435456 4831838208 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2798 g2799
theorem g2800 : Good true 1573912576 805306368 4831838208 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2800 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3206 : Good true 1573912576 536870912 4831838208 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3205 g2800
def m3207 := Range.of_good n3206
theorem g2801 : Good true 1470627840 268435456 6174015488 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2801 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2802 : Good true 1677197312 268435456 6174015488 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2802 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3208 : Good true 1573912576 268435456 6174015488 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2801 g2802
theorem g2803 : Good true 1573912576 268435456 5637144576 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2803 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3209 : Good true 1573912576 268435456 5905580032 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2803 n3208
theorem g2804 : Good true 1573912576 805306368 5905580032 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2804 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3210 : Good true 1573912576 536870912 5905580032 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3209 g2804
def m3211 := Range.of_good n3210
def m3212 := Range.merge_y m3183 m3184
def m3213 := Range.merge_y m3212 m3185
def m3214 := Range.merge_y m3213 m3186
def m3215 := Range.merge_y m3214 m3193
def m3216 := Range.merge_y m3215 m3203
def m3217 := Range.merge_y m3216 m3204
def m3218 := Range.merge_y m3217 m3207
def m3219 := Range.merge_y m3218 m3211
theorem g2805 : Good true 1573912576 1610612736 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2805 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3220 := Range.of_good g2805
theorem g2806 : Good true 1573912576 1610612736 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2806 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3221 := Range.of_good g2806
theorem g2807 : Good true 1573912576 1610612736 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2807 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3222 := Range.of_good g2807
theorem g2808 : Good true 1418985472 2013265920 939524096 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2808 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2809 : Good true 1522270208 2013265920 939524096 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2809 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3223 : Good true 1470627840 2013265920 939524096 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2808 g2809
theorem g2810 : Good true 1470627840 2013265920 671088640 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2810 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3224 : Good true 1470627840 2013265920 805306368 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2810 n3223
theorem g2811 : Good true 1470627840 1744830464 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2811 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3225 : Good true 1470627840 1879048192 805306368 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2811 n3224
theorem g2812 : Good true 1625554944 2013265920 939524096 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2812 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2813 : Good true 1728839680 2013265920 939524096 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2813 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3226 : Good true 1677197312 2013265920 939524096 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2812 g2813
theorem g2814 : Good true 1677197312 2013265920 671088640 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2814 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3227 : Good true 1677197312 2013265920 805306368 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2814 n3226
theorem g2815 : Good true 1677197312 1744830464 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2815 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3228 : Good true 1677197312 1879048192 805306368 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2815 n3227
theorem n3229 : Good true 1573912576 1879048192 805306368 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3225 n3228
theorem g2816 : Good true 1573912576 1879048192 268435456 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2816 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3230 : Good true 1573912576 1879048192 536870912 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2816 n3229
theorem g2817 : Good true 1573912576 1342177280 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2817 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3231 : Good true 1573912576 1610612736 536870912 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) g2817 n3230
def m3232 := Range.of_good n3231
theorem g2818 : Good true 1470627840 1207959552 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2818 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2819 : Good true 1470627840 1476395008 1342177280 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2819 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3233 : Good true 1470627840 1342177280 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2818 g2819
theorem g2820 : Good true 1677197312 1342177280 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2820 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3234 : Good true 1573912576 1342177280 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3233 g2820
theorem g2821 : Good true 1470627840 1207959552 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2821 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2822 : Good true 1470627840 1207959552 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2822 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3235 : Good true 1470627840 1207959552 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2821 g2822
theorem g2823 : Good true 1418985472 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2823 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2824 : Good true 1522270208 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2824 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3236 : Good true 1470627840 1476395008 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2823 g2824
theorem g2825 : Good true 1470627840 1476395008 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2825 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3237 : Good true 1470627840 1476395008 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3236 g2825
theorem n3238 : Good true 1470627840 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3235 n3237
theorem g2826 : Good true 1677197312 1207959552 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2826 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2827 : Good true 1677197312 1207959552 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2827 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3239 : Good true 1677197312 1207959552 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2826 g2827
theorem g2828 : Good true 1625554944 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2828 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2829 : Good true 1728839680 1476395008 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2829 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3240 : Good true 1677197312 1476395008 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2828 g2829
theorem g2830 : Good true 1677197312 1476395008 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2830 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3241 : Good true 1677197312 1476395008 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3240 g2830
theorem n3242 : Good true 1677197312 1342177280 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3239 n3241
theorem n3243 : Good true 1573912576 1342177280 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3238 n3242
theorem n3244 : Good true 1573912576 1342177280 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3234 n3243
theorem g2831 : Good true 1418985472 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2831 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2832 : Good true 1522270208 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2832 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3245 : Good true 1470627840 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2831 g2832
theorem g2833 : Good true 1470627840 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2833 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3246 : Good true 1470627840 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2833 n3245
theorem g2834 : Good true 1470627840 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2834 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2835 : Good true 1470627840 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2835 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3247 : Good true 1470627840 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2834 g2835
theorem n3248 : Good true 1470627840 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3246 n3247
theorem g2836 : Good true 1625554944 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2836 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2837 : Good true 1728839680 1744830464 1476395008 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2837 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3249 : Good true 1677197312 1744830464 1476395008 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2836 g2837
theorem g2838 : Good true 1677197312 1744830464 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2838 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3250 : Good true 1677197312 1744830464 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2838 n3249
theorem g2839 : Good true 1677197312 2013265920 1207959552 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2839 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2840 : Good true 1677197312 2013265920 1476395008 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2840 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3251 : Good true 1677197312 2013265920 1342177280 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2839 g2840
theorem n3252 : Good true 1677197312 1879048192 1342177280 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3250 n3251
theorem n3253 : Good true 1573912576 1879048192 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3248 n3252
theorem g2841 : Good true 1418985472 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2841 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2842 : Good true 1522270208 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2842 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3254 : Good true 1470627840 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2841 g2842
theorem g2843 : Good true 1470627840 1744830464 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2843 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3255 : Good true 1470627840 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3254 g2843
theorem g2844 : Good true 1470627840 2013265920 1744830464 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2844 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2845 : Good true 1470627840 2013265920 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2845 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3256 : Good true 1470627840 2013265920 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) g2844 g2845
theorem n3257 : Good true 1470627840 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3255 n3256
theorem g2846 : Good true 1625554944 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2846 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2847 : Good true 1728839680 1744830464 1744830464 51642368 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2847 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3258 : Good true 1677197312 1744830464 1744830464 103284736 134217728 134217728 :=
  good_split_t true _ _ _ _ _ _ 51642368 (by decide) g2846 g2847
theorem g2848 : Good true 1677197312 1744830464 2013265920 103284736 134217728 134217728 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2848 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3259 : Good true 1677197312 1744830464 1879048192 103284736 134217728 268435456 :=
  good_split_y true _ _ _ _ _ _ 134217728 (by decide) n3258 g2848
theorem g2849 : Good true 1677197312 2013265920 1879048192 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2849 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3260 : Good true 1677197312 1879048192 1879048192 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) n3259 g2849
theorem n3261 : Good true 1573912576 1879048192 1879048192 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3257 n3260
theorem n3262 : Good true 1573912576 1879048192 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3253 n3261
theorem n3263 : Good true 1573912576 1610612736 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3244 n3262
def m3264 := Range.of_good n3263
theorem g2850 : Good true 1470627840 1207959552 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2850 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2851 : Good true 1470627840 1476395008 2415919104 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2851 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3265 : Good true 1470627840 1342177280 2415919104 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2850 g2851
theorem g2852 : Good true 1677197312 1342177280 2415919104 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2852 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3266 : Good true 1573912576 1342177280 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) n3265 g2852
theorem g2853 : Good true 1573912576 1342177280 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2853 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3267 : Good true 1573912576 1342177280 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3266 g2853
theorem g2854 : Good true 1470627840 1879048192 2415919104 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2854 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2855 : Good true 1677197312 1879048192 2415919104 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2855 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3268 : Good true 1573912576 1879048192 2415919104 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2854 g2855
theorem g2856 : Good true 1573912576 1879048192 2952790016 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2856 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3269 : Good true 1573912576 1879048192 2684354560 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3268 g2856
theorem n3270 : Good true 1573912576 1610612736 2684354560 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3267 n3269
def m3271 := Range.of_good n3270
theorem g2857 : Good true 1573912576 1610612736 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2857 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3272 := Range.of_good g2857
theorem g2858 : Good true 1573912576 1610612736 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2858 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3273 := Range.of_good g2858
theorem g2859 : Good true 1573912576 1610612736 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2859 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3274 := Range.of_good g2859
def m3275 := Range.merge_y m3220 m3221
def m3276 := Range.merge_y m3275 m3222
def m3277 := Range.merge_y m3276 m3232
def m3278 := Range.merge_y m3277 m3264
def m3279 := Range.merge_y m3278 m3271
def m3280 := Range.merge_y m3279 m3272
def m3281 := Range.merge_y m3280 m3273
def m3282 := Range.merge_y m3281 m3274
theorem g2860 : Good true 1573912576 2684354560 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2860 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3283 := Range.of_good g2860
theorem g2861 : Good true 1573912576 2684354560 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2861 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3284 := Range.of_good g2861
theorem g2862 : Good true 1573912576 2684354560 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2862 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3285 := Range.of_good g2862
theorem g2863 : Good true 1677197312 2281701376 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2863 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2864 : Good true 1677197312 2550136832 805306368 103284736 134217728 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2864 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3286 : Good true 1677197312 2415919104 805306368 103284736 268435456 268435456 :=
  good_split_x true _ _ _ _ _ _ 134217728 (by decide) g2863 g2864
theorem g2865 : Good true 1470627840 2415919104 805306368 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2865 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3287 : Good true 1573912576 2415919104 805306368 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2865 n3286
theorem g2866 : Good true 1573912576 2415919104 268435456 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2866 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3288 : Good true 1573912576 2415919104 536870912 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) g2866 n3287
theorem g2867 : Good true 1573912576 2952790016 536870912 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2867 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3289 : Good true 1573912576 2684354560 536870912 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3288 g2867
def m3290 := Range.of_good n3289
theorem g2868 : Good true 1470627840 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2868 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem g2869 : Good true 1677197312 2415919104 1342177280 103284736 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2869 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3291 : Good true 1573912576 2415919104 1342177280 206569472 268435456 268435456 :=
  good_split_t true _ _ _ _ _ _ 103284736 (by decide) g2868 g2869
theorem g2870 : Good true 1573912576 2415919104 1879048192 206569472 268435456 268435456 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2870 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3292 : Good true 1573912576 2415919104 1610612736 206569472 268435456 536870912 :=
  good_split_y true _ _ _ _ _ _ 268435456 (by decide) n3291 g2870
theorem g2871 : Good true 1573912576 2952790016 1610612736 206569472 268435456 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2871 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem n3293 : Good true 1573912576 2684354560 1610612736 206569472 536870912 536870912 :=
  good_split_x true _ _ _ _ _ _ 268435456 (by decide) n3292 g2871
def m3294 := Range.of_good n3293
theorem g2872 : Good true 1573912576 2684354560 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2872 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3295 := Range.of_good g2872
theorem g2873 : Good true 1573912576 2684354560 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2873 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3296 := Range.of_good g2873
theorem g2874 : Good true 1573912576 2684354560 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2874 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3297 := Range.of_good g2874
theorem g2875 : Good true 1573912576 2684354560 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2875 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3298 := Range.of_good g2875
def m3299 := Range.merge_y m3283 m3284
def m3300 := Range.merge_y m3299 m3285
def m3301 := Range.merge_y m3300 m3290
def m3302 := Range.merge_y m3301 m3294
def m3303 := Range.merge_y m3302 m3295
def m3304 := Range.merge_y m3303 m3296
def m3305 := Range.merge_y m3304 m3297
def m3306 := Range.merge_y m3305 m3298
theorem g2876 : Good true 1573912576 3758096384 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2876 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3307 := Range.of_good g2876
theorem g2877 : Good true 1573912576 3758096384 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2877 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3308 := Range.of_good g2877
theorem g2878 : Good true 1573912576 3758096384 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2878 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3309 := Range.of_good g2878
theorem g2879 : Good true 1573912576 3758096384 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2879 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3310 := Range.of_good g2879
theorem g2880 : Good true 1573912576 3758096384 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2880 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3311 := Range.of_good g2880
theorem g2881 : Good true 1573912576 3758096384 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2881 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3312 := Range.of_good g2881
theorem g2882 : Good true 1573912576 3758096384 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2882 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3313 := Range.of_good g2882
theorem g2883 : Good true 1573912576 3758096384 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2883 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3314 := Range.of_good g2883
theorem g2884 : Good true 1573912576 3758096384 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2884 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3315 := Range.of_good g2884
def m3316 := Range.merge_y m3307 m3308
def m3317 := Range.merge_y m3316 m3309
def m3318 := Range.merge_y m3317 m3310
def m3319 := Range.merge_y m3318 m3311
def m3320 := Range.merge_y m3319 m3312
def m3321 := Range.merge_y m3320 m3313
def m3322 := Range.merge_y m3321 m3314
def m3323 := Range.merge_y m3322 m3315
theorem g2885 : Good true 1573912576 4831838208 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2885 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3324 := Range.of_good g2885
theorem g2886 : Good true 1573912576 4831838208 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2886 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3325 := Range.of_good g2886
theorem g2887 : Good true 1573912576 4831838208 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2887 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3326 := Range.of_good g2887
theorem g2888 : Good true 1573912576 4831838208 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2888 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3327 := Range.of_good g2888
theorem g2889 : Good true 1573912576 4831838208 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2889 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3328 := Range.of_good g2889
theorem g2890 : Good true 1573912576 4831838208 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2890 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3329 := Range.of_good g2890
theorem g2891 : Good true 1573912576 4831838208 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2891 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3330 := Range.of_good g2891
theorem g2892 : Good true 1573912576 4831838208 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2892 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3331 := Range.of_good g2892
theorem g2893 : Good true 1573912576 4831838208 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2893 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3332 := Range.of_good g2893
def m3333 := Range.merge_y m3324 m3325
def m3334 := Range.merge_y m3333 m3326
def m3335 := Range.merge_y m3334 m3327
def m3336 := Range.merge_y m3335 m3328
def m3337 := Range.merge_y m3336 m3329
def m3338 := Range.merge_y m3337 m3330
def m3339 := Range.merge_y m3338 m3331
def m3340 := Range.merge_y m3339 m3332
theorem g2894 : Good true 1573912576 5905580032 (-2684354560) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2894 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3341 := Range.of_good g2894
theorem g2895 : Good true 1573912576 5905580032 (-1610612736) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2895 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3342 := Range.of_good g2895
theorem g2896 : Good true 1573912576 5905580032 (-536870912) 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2896 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3343 := Range.of_good g2896
theorem g2897 : Good true 1573912576 5905580032 536870912 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2897 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3344 := Range.of_good g2897
theorem g2898 : Good true 1573912576 5905580032 1610612736 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2898 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3345 := Range.of_good g2898
theorem g2899 : Good true 1573912576 5905580032 2684354560 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2899 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3346 := Range.of_good g2899
theorem g2900 : Good true 1573912576 5905580032 3758096384 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2900 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3347 := Range.of_good g2900
theorem g2901 : Good true 1573912576 5905580032 4831838208 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2901 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3348 := Range.of_good g2901
theorem g2902 : Good true 1573912576 5905580032 5905580032 206569472 536870912 536870912 :=
  ver_sound true 60 _ _ _ _ _ _ Data.c2902 (by decide) (by decide) (by decide) (by decide) (by decide)
def m3349 := Range.of_good g2902
def m3350 := Range.merge_y m3341 m3342
def m3351 := Range.merge_y m3350 m3343
def m3352 := Range.merge_y m3351 m3344
def m3353 := Range.merge_y m3352 m3345
def m3354 := Range.merge_y m3353 m3346
def m3355 := Range.merge_y m3354 m3347
def m3356 := Range.merge_y m3355 m3348
def m3357 := Range.merge_y m3356 m3349
def m3358 := Range.merge_x m3148 m3165
def m3359 := Range.merge_x m3358 m3182
def m3360 := Range.merge_x m3359 m3219
def m3361 := Range.merge_x m3360 m3282
def m3362 := Range.merge_x m3361 m3306
def m3363 := Range.merge_x m3362 m3323
def m3364 := Range.merge_x m3363 m3340
def m3365 := Range.merge_x m3364 m3357
def m3366 := Range.merge_t m2630 m2895
def m3367 := Range.merge_t m3366 m3131
def m3368 := Range.merge_t m3367 m3365

def region_S := m2225
def region_C := m3368

end SquareCover.Large
