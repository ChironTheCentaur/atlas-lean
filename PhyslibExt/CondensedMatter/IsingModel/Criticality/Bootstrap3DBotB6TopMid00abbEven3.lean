/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00abbCore

/-!
# Mixed Even Chunk 3 for `[0.517044,0.517088]x[1.399063,1.399125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6tm_00abb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00abb_ev6_0 :
    b6tm_00abb_evBoxOk 6 ⟨1792, 1793, 256, 31, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1 :
    b6tm_00abb_evBoxOk 6 ⟨1793, 1794, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_2 :
    b6tm_00abb_evBoxOk 6 ⟨1794, 1795, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_3 :
    b6tm_00abb_evBoxOk 6 ⟨1795, 1796, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_4 :
    b6tm_00abb_evBoxOk 6 ⟨1796, 1797, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_5 :
    b6tm_00abb_evBoxOk 6 ⟨1797, 1798, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_6 :
    b6tm_00abb_evBoxOk 6 ⟨1798, 1799, 256, 31, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_7 :
    b6tm_00abb_evBoxOk 6 ⟨1799, 1800, 256, 31, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_8 :
    b6tm_00abb_evBoxOk 6 ⟨1800, 1801, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_9 :
    b6tm_00abb_evBoxOk 6 ⟨1801, 1802, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_10 :
    b6tm_00abb_evBoxOk 6 ⟨1802, 1803, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_11 :
    b6tm_00abb_evBoxOk 6 ⟨1803, 1804, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_12 :
    b6tm_00abb_evBoxOk 6 ⟨1804, 1805, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_13 :
    b6tm_00abb_evBoxOk 6 ⟨1805, 1806, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_14 :
    b6tm_00abb_evBoxOk 6 ⟨1806, 1807, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_15 :
    b6tm_00abb_evBoxOk 6 ⟨1807, 1808, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_16 :
    b6tm_00abb_evBoxOk 6 ⟨1808, 1809, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_17 :
    b6tm_00abb_evBoxOk 6 ⟨1809, 1810, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_18 :
    b6tm_00abb_evBoxOk 6 ⟨1810, 1811, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_19 :
    b6tm_00abb_evBoxOk 6 ⟨1811, 1813, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_20 :
    b6tm_00abb_evBoxOk 6 ⟨1813, 1815, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_21 :
    b6tm_00abb_evBoxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_22 :
    b6tm_00abb_evBoxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_23 :
    b6tm_00abb_evBoxOk 6 ⟨1819, 1821, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_24 :
    b6tm_00abb_evBoxOk 6 ⟨1821, 1823, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_25 :
    b6tm_00abb_evBoxOk 6 ⟨1823, 1825, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_26 :
    b6tm_00abb_evBoxOk 6 ⟨1825, 1827, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_27 :
    b6tm_00abb_evBoxOk 6 ⟨1827, 1829, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_28 :
    b6tm_00abb_evBoxOk 6 ⟨1829, 1831, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_29 :
    b6tm_00abb_evBoxOk 6 ⟨1831, 1833, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_30 :
    b6tm_00abb_evBoxOk 6 ⟨1833, 1835, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_31 :
    b6tm_00abb_evBoxOk 6 ⟨1835, 1837, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_32 :
    b6tm_00abb_evBoxOk 6 ⟨1837, 1839, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_33 :
    b6tm_00abb_evBoxOk 6 ⟨1839, 1841, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_34 :
    b6tm_00abb_evBoxOk 6 ⟨1841, 1843, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_35 :
    b6tm_00abb_evBoxOk 6 ⟨1843, 1845, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_36 :
    b6tm_00abb_evBoxOk 6 ⟨1845, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_37 :
    b6tm_00abb_evBoxOk 6 ⟨1847, 1849, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_38 :
    b6tm_00abb_evBoxOk 6 ⟨1849, 1851, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_39 :
    b6tm_00abb_evBoxOk 6 ⟨1851, 1853, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_40 :
    b6tm_00abb_evBoxOk 6 ⟨1853, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_41 :
    b6tm_00abb_evBoxOk 6 ⟨1855, 1857, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_42 :
    b6tm_00abb_evBoxOk 6 ⟨1857, 1859, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_43 :
    b6tm_00abb_evBoxOk 6 ⟨1859, 1861, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_44 :
    b6tm_00abb_evBoxOk 6 ⟨1861, 1863, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_45 :
    b6tm_00abb_evBoxOk 6 ⟨1863, 1865, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_46 :
    b6tm_00abb_evBoxOk 6 ⟨1865, 1867, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_47 :
    b6tm_00abb_evBoxOk 6 ⟨1867, 1869, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_48 :
    b6tm_00abb_evBoxOk 6 ⟨1869, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_49 :
    b6tm_00abb_evBoxOk 6 ⟨1871, 1873, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_50 :
    b6tm_00abb_evBoxOk 6 ⟨1873, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_51 :
    b6tm_00abb_evBoxOk 6 ⟨1875, 1877, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_52 :
    b6tm_00abb_evBoxOk 6 ⟨1877, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_53 :
    b6tm_00abb_evBoxOk 6 ⟨1879, 1881, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_54 :
    b6tm_00abb_evBoxOk 6 ⟨1881, 1883, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_55 :
    b6tm_00abb_evBoxOk 6 ⟨1883, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_56 :
    b6tm_00abb_evBoxOk 6 ⟨1885, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_57 :
    b6tm_00abb_evBoxOk 6 ⟨1887, 1889, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_58 :
    b6tm_00abb_evBoxOk 6 ⟨1889, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_59 :
    b6tm_00abb_evBoxOk 6 ⟨1891, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_60 :
    b6tm_00abb_evBoxOk 6 ⟨1893, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_61 :
    b6tm_00abb_evBoxOk 6 ⟨1895, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_62 :
    b6tm_00abb_evBoxOk 6 ⟨1897, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_63 :
    b6tm_00abb_evBoxOk 6 ⟨1899, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_64 :
    b6tm_00abb_evBoxOk 6 ⟨1901, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_65 :
    b6tm_00abb_evBoxOk 6 ⟨1903, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_66 :
    b6tm_00abb_evBoxOk 6 ⟨1905, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_67 :
    b6tm_00abb_evBoxOk 6 ⟨1907, 1909, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_68 :
    b6tm_00abb_evBoxOk 6 ⟨1909, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_69 :
    b6tm_00abb_evBoxOk 6 ⟨1911, 1913, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_70 :
    b6tm_00abb_evBoxOk 6 ⟨1913, 1915, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_71 :
    b6tm_00abb_evBoxOk 6 ⟨1915, 1917, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_72 :
    b6tm_00abb_evBoxOk 6 ⟨1917, 1919, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_73 :
    b6tm_00abb_evBoxOk 6 ⟨1919, 1921, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_74 :
    b6tm_00abb_evBoxOk 6 ⟨1921, 1923, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_75 :
    b6tm_00abb_evBoxOk 6 ⟨1923, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_76 :
    b6tm_00abb_evBoxOk 6 ⟨1925, 1927, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_77 :
    b6tm_00abb_evBoxOk 6 ⟨1927, 1929, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_78 :
    b6tm_00abb_evBoxOk 6 ⟨1929, 1931, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_79 :
    b6tm_00abb_evBoxOk 6 ⟨1931, 1933, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_80 :
    b6tm_00abb_evBoxOk 6 ⟨1933, 1935, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_81 :
    b6tm_00abb_evBoxOk 6 ⟨1935, 1937, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_82 :
    b6tm_00abb_evBoxOk 6 ⟨1937, 1939, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_83 :
    b6tm_00abb_evBoxOk 6 ⟨1939, 1941, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_84 :
    b6tm_00abb_evBoxOk 6 ⟨1941, 1943, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_85 :
    b6tm_00abb_evBoxOk 6 ⟨1943, 1945, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_86 :
    b6tm_00abb_evBoxOk 6 ⟨1945, 1947, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_87 :
    b6tm_00abb_evBoxOk 6 ⟨1947, 1949, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_88 :
    b6tm_00abb_evBoxOk 6 ⟨1949, 1951, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_89 :
    b6tm_00abb_evBoxOk 6 ⟨1951, 1953, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_90 :
    b6tm_00abb_evBoxOk 6 ⟨1953, 1955, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_91 :
    b6tm_00abb_evBoxOk 6 ⟨1955, 1957, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_92 :
    b6tm_00abb_evBoxOk 6 ⟨1957, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_93 :
    b6tm_00abb_evBoxOk 6 ⟨1959, 1961, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_94 :
    b6tm_00abb_evBoxOk 6 ⟨1961, 1963, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_95 :
    b6tm_00abb_evBoxOk 6 ⟨1963, 1965, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_96 :
    b6tm_00abb_evBoxOk 6 ⟨1965, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_97 :
    b6tm_00abb_evBoxOk 6 ⟨1967, 1969, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_98 :
    b6tm_00abb_evBoxOk 6 ⟨1969, 1971, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_99 :
    b6tm_00abb_evBoxOk 6 ⟨1971, 1973, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_100 :
    b6tm_00abb_evBoxOk 6 ⟨1973, 1975, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_101 :
    b6tm_00abb_evBoxOk 6 ⟨1975, 1977, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_102 :
    b6tm_00abb_evBoxOk 6 ⟨1977, 1979, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_103 :
    b6tm_00abb_evBoxOk 6 ⟨1979, 1981, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_104 :
    b6tm_00abb_evBoxOk 6 ⟨1981, 1983, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_105 :
    b6tm_00abb_evBoxOk 6 ⟨1983, 1985, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_106 :
    b6tm_00abb_evBoxOk 6 ⟨1985, 1987, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_107 :
    b6tm_00abb_evBoxOk 6 ⟨1987, 1989, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_108 :
    b6tm_00abb_evBoxOk 6 ⟨1989, 1991, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_109 :
    b6tm_00abb_evBoxOk 6 ⟨1991, 1993, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_110 :
    b6tm_00abb_evBoxOk 6 ⟨1993, 1995, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_111 :
    b6tm_00abb_evBoxOk 6 ⟨1995, 1997, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_112 :
    b6tm_00abb_evBoxOk 6 ⟨1997, 1999, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_113 :
    b6tm_00abb_evBoxOk 6 ⟨1999, 2001, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_114 :
    b6tm_00abb_evBoxOk 6 ⟨2001, 2003, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_115 :
    b6tm_00abb_evBoxOk 6 ⟨2003, 2005, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_116 :
    b6tm_00abb_evBoxOk 6 ⟨2005, 2007, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_117 :
    b6tm_00abb_evBoxOk 6 ⟨2007, 2009, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_118 :
    b6tm_00abb_evBoxOk 6 ⟨2009, 2011, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_119 :
    b6tm_00abb_evBoxOk 6 ⟨2011, 2012, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_120 :
    b6tm_00abb_evBoxOk 6 ⟨2012, 2013, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_121 :
    b6tm_00abb_evBoxOk 6 ⟨2013, 2014, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_122 :
    b6tm_00abb_evBoxOk 6 ⟨2014, 2015, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_123 :
    b6tm_00abb_evBoxOk 6 ⟨2015, 2016, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_124 :
    b6tm_00abb_evBoxOk 6 ⟨2016, 2017, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_125 :
    b6tm_00abb_evBoxOk 6 ⟨2017, 2018, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_126 :
    b6tm_00abb_evBoxOk 6 ⟨2018, 2019, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_127 :
    b6tm_00abb_evBoxOk 6 ⟨2019, 2020, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_128 :
    b6tm_00abb_evBoxOk 6 ⟨2020, 2021, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_129 :
    b6tm_00abb_evBoxOk 6 ⟨2021, 2022, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_130 :
    b6tm_00abb_evBoxOk 6 ⟨2022, 2023, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_131 :
    b6tm_00abb_evBoxOk 6 ⟨2023, 2024, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_132 :
    b6tm_00abb_evBoxOk 6 ⟨2024, 2025, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_133 :
    b6tm_00abb_evBoxOk 6 ⟨2025, 2026, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_134 :
    b6tm_00abb_evBoxOk 6 ⟨2026, 2027, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_135 :
    b6tm_00abb_evBoxOk 6 ⟨2027, 2028, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_136 :
    b6tm_00abb_evBoxOk 6 ⟨2028, 2029, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_137 :
    b6tm_00abb_evBoxOk 6 ⟨2029, 2030, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_138 :
    b6tm_00abb_evBoxOk 6 ⟨2030, 2031, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_139 :
    b6tm_00abb_evBoxOk 6 ⟨2031, 2032, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_140 :
    b6tm_00abb_evBoxOk 6 ⟨2032, 2033, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_141 :
    b6tm_00abb_evBoxOk 6 ⟨2033, 2034, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_142 :
    b6tm_00abb_evBoxOk 6 ⟨2034, 2035, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_143 :
    b6tm_00abb_evBoxOk 6 ⟨2035, 2036, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_144 :
    b6tm_00abb_evBoxOk 6 ⟨2036, 2037, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_145 :
    b6tm_00abb_evBoxOk 6 ⟨2037, 2038, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_146 :
    b6tm_00abb_evBoxOk 6 ⟨2038, 2039, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_147 :
    b6tm_00abb_evBoxOk 6 ⟨2039, 2040, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_148 :
    b6tm_00abb_evBoxOk 6 ⟨2040, 2041, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_149 :
    b6tm_00abb_evBoxOk 6 ⟨2041, 2042, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_150 :
    b6tm_00abb_evBoxOk 6 ⟨2042, 2043, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_151 :
    b6tm_00abb_evBoxOk 6 ⟨2043, 2044, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_152 :
    b6tm_00abb_evBoxOk 6 ⟨2044, 2045, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_153 :
    b6tm_00abb_evBoxOk 6 ⟨2045, 2046, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_154 :
    b6tm_00abb_evBoxOk 6 ⟨2046, 2047, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_155 :
    b6tm_00abb_evBoxOk 6 ⟨2047, 2048, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_156 :
    b6tm_00abb_evBoxOk 6 ⟨2048, 2049, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_157 :
    b6tm_00abb_evBoxOk 6 ⟨2049, 2050, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_158 :
    b6tm_00abb_evBoxOk 6 ⟨2050, 2051, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_159 :
    b6tm_00abb_evBoxOk 6 ⟨2051, 2052, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_160 :
    b6tm_00abb_evBoxOk 6 ⟨2052, 2053, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_161 :
    b6tm_00abb_evBoxOk 6 ⟨2053, 2054, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_162 :
    b6tm_00abb_evBoxOk 6 ⟨2054, 2055, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_163 :
    b6tm_00abb_evBoxOk 6 ⟨2055, 2056, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_164 :
    b6tm_00abb_evBoxOk 6 ⟨2056, 2057, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_165 :
    b6tm_00abb_evBoxOk 6 ⟨2057, 2058, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_166 :
    b6tm_00abb_evBoxOk 6 ⟨2058, 2059, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_167 :
    b6tm_00abb_evBoxOk 6 ⟨2059, 2060, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_168 :
    b6tm_00abb_evBoxOk 6 ⟨2060, 2061, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_169 :
    b6tm_00abb_evBoxOk 6 ⟨2061, 2062, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_170 :
    b6tm_00abb_evBoxOk 6 ⟨2062, 2063, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_171 :
    b6tm_00abb_evBoxOk 6 ⟨2063, 2064, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_172 :
    b6tm_00abb_evBoxOk 6 ⟨2064, 2065, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_173 :
    b6tm_00abb_evBoxOk 6 ⟨2065, 2066, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_174 :
    b6tm_00abb_evBoxOk 6 ⟨2066, 2067, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_175 :
    b6tm_00abb_evBoxOk 6 ⟨2067, 2068, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_176 :
    b6tm_00abb_evBoxOk 6 ⟨2068, 2069, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_177 :
    b6tm_00abb_evBoxOk 6 ⟨2069, 2070, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_178 :
    b6tm_00abb_evBoxOk 6 ⟨2070, 2071, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_179 :
    b6tm_00abb_evBoxOk 6 ⟨2071, 2072, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_180 :
    b6tm_00abb_evBoxOk 6 ⟨2072, 2073, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_181 :
    b6tm_00abb_evBoxOk 6 ⟨2073, 2074, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_182 :
    b6tm_00abb_evBoxOk 6 ⟨2074, 2075, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_183 :
    b6tm_00abb_evBoxOk 6 ⟨2075, 2076, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_184 :
    b6tm_00abb_evBoxOk 6 ⟨2076, 2077, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_185 :
    b6tm_00abb_evBoxOk 6 ⟨2077, 2078, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_186 :
    b6tm_00abb_evBoxOk 6 ⟨2078, 2079, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_187 :
    b6tm_00abb_evBoxOk 6 ⟨2079, 2080, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_188 :
    b6tm_00abb_evBoxOk 6 ⟨2080, 2081, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_189 :
    b6tm_00abb_evBoxOk 6 ⟨2081, 2082, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_190 :
    b6tm_00abb_evBoxOk 6 ⟨2082, 2083, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_191 :
    b6tm_00abb_evBoxOk 6 ⟨2083, 2084, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_192 :
    b6tm_00abb_evBoxOk 6 ⟨2084, 2085, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_193 :
    b6tm_00abb_evBoxOk 6 ⟨2085, 2086, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_194 :
    b6tm_00abb_evBoxOk 6 ⟨2086, 2087, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_195 :
    b6tm_00abb_evBoxOk 6 ⟨2087, 2088, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_196 :
    b6tm_00abb_evBoxOk 6 ⟨2088, 2089, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_197 :
    b6tm_00abb_evBoxOk 6 ⟨2089, 2090, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_198 :
    b6tm_00abb_evBoxOk 6 ⟨2090, 2091, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_199 :
    b6tm_00abb_evBoxOk 6 ⟨2091, 2092, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_200 :
    b6tm_00abb_evBoxOk 6 ⟨2092, 2093, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_201 :
    b6tm_00abb_evBoxOk 6 ⟨2093, 2094, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_202 :
    b6tm_00abb_evBoxOk 6 ⟨2094, 2095, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_203 :
    b6tm_00abb_evBoxOk 6 ⟨2095, 2096, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_204 :
    b6tm_00abb_evBoxOk 6 ⟨2096, 2097, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_205 :
    b6tm_00abb_evBoxOk 6 ⟨2097, 2098, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_206 :
    b6tm_00abb_evBoxOk 6 ⟨2098, 2099, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_207 :
    b6tm_00abb_evBoxOk 6 ⟨2099, 2100, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_208 :
    b6tm_00abb_evBoxOk 6 ⟨2100, 2101, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_209 :
    b6tm_00abb_evBoxOk 6 ⟨2101, 2102, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_210 :
    b6tm_00abb_evBoxOk 6 ⟨2102, 2103, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_211 :
    b6tm_00abb_evBoxOk 6 ⟨2103, 2104, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_212 :
    b6tm_00abb_evBoxOk 6 ⟨2104, 2105, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_213 :
    b6tm_00abb_evBoxOk 6 ⟨2105, 2106, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_214 :
    b6tm_00abb_evBoxOk 6 ⟨2106, 2107, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_215 :
    b6tm_00abb_evBoxOk 6 ⟨2107, 2108, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_216 :
    b6tm_00abb_evBoxOk 6 ⟨2108, 2109, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_217 :
    b6tm_00abb_evBoxOk 6 ⟨2109, 2110, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_218 :
    b6tm_00abb_evBoxOk 6 ⟨2110, 2111, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_219 :
    b6tm_00abb_evBoxOk 6 ⟨2111, 2112, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_220 :
    b6tm_00abb_evBoxOk 6 ⟨2112, 2113, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_221 :
    b6tm_00abb_evBoxOk 6 ⟨2113, 2114, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_222 :
    b6tm_00abb_evBoxOk 6 ⟨2114, 2115, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_223 :
    b6tm_00abb_evBoxOk 6 ⟨2115, 2116, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_224 :
    b6tm_00abb_evBoxOk 6 ⟨2116, 2117, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_225 :
    b6tm_00abb_evBoxOk 6 ⟨2117, 2118, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_226 :
    b6tm_00abb_evBoxOk 6 ⟨2118, 2119, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_227 :
    b6tm_00abb_evBoxOk 6 ⟨2119, 2120, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_228 :
    b6tm_00abb_evBoxOk 6 ⟨2120, 2121, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_229 :
    b6tm_00abb_evBoxOk 6 ⟨2121, 2122, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_230 :
    b6tm_00abb_evBoxOk 6 ⟨2122, 2123, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_231 :
    b6tm_00abb_evBoxOk 6 ⟨2123, 2124, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_232 :
    b6tm_00abb_evBoxOk 6 ⟨2124, 2125, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_233 :
    b6tm_00abb_evBoxOk 6 ⟨2125, 2126, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_234 :
    b6tm_00abb_evBoxOk 6 ⟨2126, 2127, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_235 :
    b6tm_00abb_evBoxOk 6 ⟨2127, 2128, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_236 :
    b6tm_00abb_evBoxOk 6 ⟨2128, 2129, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_237 :
    b6tm_00abb_evBoxOk 6 ⟨2129, 2130, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_238 :
    b6tm_00abb_evBoxOk 6 ⟨2130, 2131, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_239 :
    b6tm_00abb_evBoxOk 6 ⟨2131, 2132, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_240 :
    b6tm_00abb_evBoxOk 6 ⟨2132, 2133, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_241 :
    b6tm_00abb_evBoxOk 6 ⟨2133, 2134, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_242 :
    b6tm_00abb_evBoxOk 6 ⟨2134, 2135, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_243 :
    b6tm_00abb_evBoxOk 6 ⟨2135, 2136, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_244 :
    b6tm_00abb_evBoxOk 6 ⟨2136, 2137, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_245 :
    b6tm_00abb_evBoxOk 6 ⟨2137, 2138, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_246 :
    b6tm_00abb_evBoxOk 6 ⟨2138, 2139, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_247 :
    b6tm_00abb_evBoxOk 6 ⟨2139, 2140, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_248 :
    b6tm_00abb_evBoxOk 6 ⟨2140, 2141, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_249 :
    b6tm_00abb_evBoxOk 6 ⟨2141, 2142, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_250 :
    b6tm_00abb_evBoxOk 6 ⟨2142, 2143, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_251 :
    b6tm_00abb_evBoxOk 6 ⟨2143, 2144, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_252 :
    b6tm_00abb_evBoxOk 6 ⟨2144, 2145, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_253 :
    b6tm_00abb_evBoxOk 6 ⟨2145, 2146, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_254 :
    b6tm_00abb_evBoxOk 6 ⟨2146, 2147, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_255 :
    b6tm_00abb_evBoxOk 6 ⟨2147, 2148, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_256 :
    b6tm_00abb_evBoxOk 6 ⟨2148, 2149, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_257 :
    b6tm_00abb_evBoxOk 6 ⟨2149, 2150, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_258 :
    b6tm_00abb_evBoxOk 6 ⟨2150, 2151, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_259 :
    b6tm_00abb_evBoxOk 6 ⟨2151, 2152, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_260 :
    b6tm_00abb_evBoxOk 6 ⟨2152, 2153, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_261 :
    b6tm_00abb_evBoxOk 6 ⟨2153, 2154, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_262 :
    b6tm_00abb_evBoxOk 6 ⟨2154, 2155, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_263 :
    b6tm_00abb_evBoxOk 6 ⟨2155, 2156, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_264 :
    b6tm_00abb_evBoxOk 6 ⟨2156, 2157, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_265 :
    b6tm_00abb_evBoxOk 6 ⟨2157, 2158, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_266 :
    b6tm_00abb_evBoxOk 6 ⟨2158, 2159, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_267 :
    b6tm_00abb_evBoxOk 6 ⟨2159, 2160, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_268 :
    b6tm_00abb_evBoxOk 6 ⟨2160, 2161, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_269 :
    b6tm_00abb_evBoxOk 6 ⟨2161, 2162, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_270 :
    b6tm_00abb_evBoxOk 6 ⟨2162, 2163, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_271 :
    b6tm_00abb_evBoxOk 6 ⟨2163, 2164, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_272 :
    b6tm_00abb_evBoxOk 6 ⟨2164, 2165, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_273 :
    b6tm_00abb_evBoxOk 6 ⟨2165, 2166, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_274 :
    b6tm_00abb_evBoxOk 6 ⟨2166, 2167, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_275 :
    b6tm_00abb_evBoxOk 6 ⟨2167, 2168, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_276 :
    b6tm_00abb_evBoxOk 6 ⟨2168, 2169, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_277 :
    b6tm_00abb_evBoxOk 6 ⟨2169, 2170, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_278 :
    b6tm_00abb_evBoxOk 6 ⟨2170, 2171, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_279 :
    b6tm_00abb_evBoxOk 6 ⟨2171, 2172, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_280 :
    b6tm_00abb_evBoxOk 6 ⟨2172, 2173, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_281 :
    b6tm_00abb_evBoxOk 6 ⟨2173, 2174, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_282 :
    b6tm_00abb_evBoxOk 6 ⟨2174, 2175, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_283 :
    b6tm_00abb_evBoxOk 6 ⟨2175, 2176, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_284 :
    b6tm_00abb_evBoxOk 6 ⟨2176, 2177, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_285 :
    b6tm_00abb_evBoxOk 6 ⟨2177, 2178, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_286 :
    b6tm_00abb_evBoxOk 6 ⟨2178, 2179, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_287 :
    b6tm_00abb_evBoxOk 6 ⟨2179, 2180, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_288 :
    b6tm_00abb_evBoxOk 6 ⟨2180, 2181, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_289 :
    b6tm_00abb_evBoxOk 6 ⟨2181, 2182, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_290 :
    b6tm_00abb_evBoxOk 6 ⟨2182, 2183, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_291 :
    b6tm_00abb_evBoxOk 6 ⟨2183, 2184, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_292 :
    b6tm_00abb_evBoxOk 6 ⟨2184, 2185, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_293 :
    b6tm_00abb_evBoxOk 6 ⟨2185, 2186, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_294 :
    b6tm_00abb_evBoxOk 6 ⟨2186, 2187, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_295 :
    b6tm_00abb_evBoxOk 6 ⟨2187, 2188, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_296 :
    b6tm_00abb_evBoxOk 6 ⟨2188, 2189, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_297 :
    b6tm_00abb_evBoxOk 6 ⟨2189, 2190, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_298 :
    b6tm_00abb_evBoxOk 6 ⟨2190, 2191, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_299 :
    b6tm_00abb_evBoxOk 6 ⟨2191, 2192, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_300 :
    b6tm_00abb_evBoxOk 6 ⟨2192, 2193, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_301 :
    b6tm_00abb_evBoxOk 6 ⟨2193, 2194, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_302 :
    b6tm_00abb_evBoxOk 6 ⟨2194, 2195, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_303 :
    b6tm_00abb_evBoxOk 6 ⟨2195, 2196, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_304 :
    b6tm_00abb_evBoxOk 6 ⟨2196, 2197, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_305 :
    b6tm_00abb_evBoxOk 6 ⟨2197, 2198, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_306 :
    b6tm_00abb_evBoxOk 6 ⟨2198, 2199, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_307 :
    b6tm_00abb_evBoxOk 6 ⟨2199, 2200, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_308 :
    b6tm_00abb_evBoxOk 6 ⟨2200, 2201, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_309 :
    b6tm_00abb_evBoxOk 6 ⟨2201, 2202, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_310 :
    b6tm_00abb_evBoxOk 6 ⟨2202, 2203, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_311 :
    b6tm_00abb_evBoxOk 6 ⟨2203, 2204, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_312 :
    b6tm_00abb_evBoxOk 6 ⟨2204, 2205, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_313 :
    b6tm_00abb_evBoxOk 6 ⟨2205, 2206, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_314 :
    b6tm_00abb_evBoxOk 6 ⟨2206, 2207, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_315 :
    b6tm_00abb_evBoxOk 6 ⟨2207, 2208, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_316 :
    b6tm_00abb_evBoxOk 6 ⟨2208, 2209, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_317 :
    b6tm_00abb_evBoxOk 6 ⟨2209, 2210, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_318 :
    b6tm_00abb_evBoxOk 6 ⟨2210, 2211, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_319 :
    b6tm_00abb_evBoxOk 6 ⟨2211, 2212, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_320 :
    b6tm_00abb_evBoxOk 6 ⟨2212, 2213, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_321 :
    b6tm_00abb_evBoxOk 6 ⟨2213, 2214, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_322 :
    b6tm_00abb_evBoxOk 6 ⟨2214, 2215, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_323 :
    b6tm_00abb_evBoxOk 6 ⟨2215, 2216, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_324 :
    b6tm_00abb_evBoxOk 6 ⟨2216, 2217, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_325 :
    b6tm_00abb_evBoxOk 6 ⟨2217, 2218, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_326 :
    b6tm_00abb_evBoxOk 6 ⟨2218, 2219, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_327 :
    b6tm_00abb_evBoxOk 6 ⟨2219, 2220, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_328 :
    b6tm_00abb_evBoxOk 6 ⟨2220, 2221, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_329 :
    b6tm_00abb_evBoxOk 6 ⟨2221, 2222, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_330 :
    b6tm_00abb_evBoxOk 6 ⟨2222, 2223, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_331 :
    b6tm_00abb_evBoxOk 6 ⟨2223, 2224, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_332 :
    b6tm_00abb_evBoxOk 6 ⟨2224, 2225, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_333 :
    b6tm_00abb_evBoxOk 6 ⟨2225, 2226, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_334 :
    b6tm_00abb_evBoxOk 6 ⟨2226, 2227, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_335 :
    b6tm_00abb_evBoxOk 6 ⟨2227, 2228, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_336 :
    b6tm_00abb_evBoxOk 6 ⟨2228, 2229, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_337 :
    b6tm_00abb_evBoxOk 6 ⟨2229, 2230, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_338 :
    b6tm_00abb_evBoxOk 6 ⟨2230, 2231, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_339 :
    b6tm_00abb_evBoxOk 6 ⟨2231, 2232, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_340 :
    b6tm_00abb_evBoxOk 6 ⟨2232, 2233, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_341 :
    b6tm_00abb_evBoxOk 6 ⟨2233, 2234, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_342 :
    b6tm_00abb_evBoxOk 6 ⟨2234, 2235, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_343 :
    b6tm_00abb_evBoxOk 6 ⟨2235, 2236, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_344 :
    b6tm_00abb_evBoxOk 6 ⟨2236, 2237, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_345 :
    b6tm_00abb_evBoxOk 6 ⟨2237, 2238, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_346 :
    b6tm_00abb_evBoxOk 6 ⟨2238, 2239, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_347 :
    b6tm_00abb_evBoxOk 6 ⟨2239, 2240, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_348 :
    b6tm_00abb_evBoxOk 6 ⟨2240, 2241, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_349 :
    b6tm_00abb_evBoxOk 6 ⟨2241, 2242, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_350 :
    b6tm_00abb_evBoxOk 6 ⟨2242, 2243, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_351 :
    b6tm_00abb_evBoxOk 6 ⟨2243, 2244, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_352 :
    b6tm_00abb_evBoxOk 6 ⟨2244, 2245, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_353 :
    b6tm_00abb_evBoxOk 6 ⟨2245, 2246, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_354 :
    b6tm_00abb_evBoxOk 6 ⟨2246, 2247, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_355 :
    b6tm_00abb_evBoxOk 6 ⟨2247, 2248, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_356 :
    b6tm_00abb_evBoxOk 6 ⟨2248, 2249, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_357 :
    b6tm_00abb_evBoxOk 6 ⟨2249, 2250, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_358 :
    b6tm_00abb_evBoxOk 6 ⟨2250, 2251, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_359 :
    b6tm_00abb_evBoxOk 6 ⟨2251, 2252, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_360 :
    b6tm_00abb_evBoxOk 6 ⟨2252, 2253, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_361 :
    b6tm_00abb_evBoxOk 6 ⟨2253, 2254, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_362 :
    b6tm_00abb_evBoxOk 6 ⟨2254, 2255, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_363 :
    b6tm_00abb_evBoxOk 6 ⟨2255, 2256, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_364 :
    b6tm_00abb_evBoxOk 6 ⟨2256, 2257, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_365 :
    b6tm_00abb_evBoxOk 6 ⟨2257, 2258, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_366 :
    b6tm_00abb_evBoxOk 6 ⟨2258, 2259, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_367 :
    b6tm_00abb_evBoxOk 6 ⟨2259, 2260, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_368 :
    b6tm_00abb_evBoxOk 6 ⟨2260, 2261, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_369 :
    b6tm_00abb_evBoxOk 6 ⟨2261, 2262, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_370 :
    b6tm_00abb_evBoxOk 6 ⟨2262, 2263, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_371 :
    b6tm_00abb_evBoxOk 6 ⟨2263, 2264, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_372 :
    b6tm_00abb_evBoxOk 6 ⟨2264, 2265, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_373 :
    b6tm_00abb_evBoxOk 6 ⟨2265, 2266, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_374 :
    b6tm_00abb_evBoxOk 6 ⟨2266, 2267, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_375 :
    b6tm_00abb_evBoxOk 6 ⟨2267, 2268, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_376 :
    b6tm_00abb_evBoxOk 6 ⟨2268, 2269, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_377 :
    b6tm_00abb_evBoxOk 6 ⟨2269, 2270, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_378 :
    b6tm_00abb_evBoxOk 6 ⟨2270, 2271, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_379 :
    b6tm_00abb_evBoxOk 6 ⟨2271, 2272, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_380 :
    b6tm_00abb_evBoxOk 6 ⟨2272, 2273, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_381 :
    b6tm_00abb_evBoxOk 6 ⟨2273, 2274, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_382 :
    b6tm_00abb_evBoxOk 6 ⟨2274, 2275, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_383 :
    b6tm_00abb_evBoxOk 6 ⟨2275, 2276, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_384 :
    b6tm_00abb_evBoxOk 6 ⟨2276, 2277, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_385 :
    b6tm_00abb_evBoxOk 6 ⟨2277, 2278, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_386 :
    b6tm_00abb_evBoxOk 6 ⟨2278, 2279, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_387 :
    b6tm_00abb_evBoxOk 6 ⟨2279, 2280, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_388 :
    b6tm_00abb_evBoxOk 6 ⟨2280, 2281, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_389 :
    b6tm_00abb_evBoxOk 6 ⟨2281, 2282, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_390 :
    b6tm_00abb_evBoxOk 6 ⟨2282, 2283, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_391 :
    b6tm_00abb_evBoxOk 6 ⟨2283, 2284, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_392 :
    b6tm_00abb_evBoxOk 6 ⟨2284, 2285, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_393 :
    b6tm_00abb_evBoxOk 6 ⟨2285, 2286, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_394 :
    b6tm_00abb_evBoxOk 6 ⟨2286, 2287, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_395 :
    b6tm_00abb_evBoxOk 6 ⟨2287, 2288, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_396 :
    b6tm_00abb_evBoxOk 6 ⟨2288, 2289, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_397 :
    b6tm_00abb_evBoxOk 6 ⟨2289, 2290, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_398 :
    b6tm_00abb_evBoxOk 6 ⟨2290, 2291, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_399 :
    b6tm_00abb_evBoxOk 6 ⟨2291, 2292, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_400 :
    b6tm_00abb_evBoxOk 6 ⟨2292, 2293, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_401 :
    b6tm_00abb_evBoxOk 6 ⟨2293, 2294, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_402 :
    b6tm_00abb_evBoxOk 6 ⟨2294, 2295, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_403 :
    b6tm_00abb_evBoxOk 6 ⟨2295, 2296, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_404 :
    b6tm_00abb_evBoxOk 6 ⟨2296, 2297, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_405 :
    b6tm_00abb_evBoxOk 6 ⟨2297, 2298, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_406 :
    b6tm_00abb_evBoxOk 6 ⟨2298, 2299, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_407 :
    b6tm_00abb_evBoxOk 6 ⟨2299, 2300, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_408 :
    b6tm_00abb_evBoxOk 6 ⟨2300, 2301, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_409 :
    b6tm_00abb_evBoxOk 6 ⟨2301, 2302, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_410 :
    b6tm_00abb_evBoxOk 6 ⟨2302, 2303, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_411 :
    b6tm_00abb_evBoxOk 6 ⟨2303, 2304, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_412 :
    b6tm_00abb_evBoxOk 6 ⟨2304, 2305, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_413 :
    b6tm_00abb_evBoxOk 6 ⟨2305, 2306, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_414 :
    b6tm_00abb_evBoxOk 6 ⟨2306, 2307, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_415 :
    b6tm_00abb_evBoxOk 6 ⟨2307, 2308, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_416 :
    b6tm_00abb_evBoxOk 6 ⟨2308, 2309, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_417 :
    b6tm_00abb_evBoxOk 6 ⟨2309, 2310, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_418 :
    b6tm_00abb_evBoxOk 6 ⟨2310, 2311, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_419 :
    b6tm_00abb_evBoxOk 6 ⟨2311, 2312, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_420 :
    b6tm_00abb_evBoxOk 6 ⟨2312, 2313, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_421 :
    b6tm_00abb_evBoxOk 6 ⟨2313, 2314, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_422 :
    b6tm_00abb_evBoxOk 6 ⟨2314, 2315, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_423 :
    b6tm_00abb_evBoxOk 6 ⟨2315, 2316, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_424 :
    b6tm_00abb_evBoxOk 6 ⟨2316, 2317, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_425 :
    b6tm_00abb_evBoxOk 6 ⟨2317, 2318, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_426 :
    b6tm_00abb_evBoxOk 6 ⟨2318, 2319, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_427 :
    b6tm_00abb_evBoxOk 6 ⟨2319, 2320, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_428 :
    b6tm_00abb_evBoxOk 6 ⟨2320, 2321, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_429 :
    b6tm_00abb_evBoxOk 6 ⟨2321, 2322, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_430 :
    b6tm_00abb_evBoxOk 6 ⟨2322, 2323, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_431 :
    b6tm_00abb_evBoxOk 6 ⟨2323, 2324, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_432 :
    b6tm_00abb_evBoxOk 6 ⟨2324, 2325, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_433 :
    b6tm_00abb_evBoxOk 6 ⟨2325, 2326, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_434 :
    b6tm_00abb_evBoxOk 6 ⟨2326, 2327, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_435 :
    b6tm_00abb_evBoxOk 6 ⟨2327, 2328, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_436 :
    b6tm_00abb_evBoxOk 6 ⟨2328, 2329, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_437 :
    b6tm_00abb_evBoxOk 6 ⟨2329, 2330, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_438 :
    b6tm_00abb_evBoxOk 6 ⟨2330, 2331, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_439 :
    b6tm_00abb_evBoxOk 6 ⟨2331, 2332, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_440 :
    b6tm_00abb_evBoxOk 6 ⟨2332, 2333, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_441 :
    b6tm_00abb_evBoxOk 6 ⟨2333, 2334, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_442 :
    b6tm_00abb_evBoxOk 6 ⟨2334, 2335, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_443 :
    b6tm_00abb_evBoxOk 6 ⟨2335, 2336, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_444 :
    b6tm_00abb_evBoxOk 6 ⟨2336, 2337, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_445 :
    b6tm_00abb_evBoxOk 6 ⟨2337, 2338, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_446 :
    b6tm_00abb_evBoxOk 6 ⟨2338, 2339, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_447 :
    b6tm_00abb_evBoxOk 6 ⟨2339, 2340, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_448 :
    b6tm_00abb_evBoxOk 6 ⟨2340, 2341, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_449 :
    b6tm_00abb_evBoxOk 6 ⟨2341, 2342, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_450 :
    b6tm_00abb_evBoxOk 6 ⟨2342, 2343, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_451 :
    b6tm_00abb_evBoxOk 6 ⟨2343, 2344, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_452 :
    b6tm_00abb_evBoxOk 6 ⟨2344, 2345, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_453 :
    b6tm_00abb_evBoxOk 6 ⟨2345, 2346, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_454 :
    b6tm_00abb_evBoxOk 6 ⟨2346, 2347, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_455 :
    b6tm_00abb_evBoxOk 6 ⟨2347, 2348, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_456 :
    b6tm_00abb_evBoxOk 6 ⟨2348, 2349, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_457 :
    b6tm_00abb_evBoxOk 6 ⟨2349, 2350, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_458 :
    b6tm_00abb_evBoxOk 6 ⟨2350, 2351, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_459 :
    b6tm_00abb_evBoxOk 6 ⟨2351, 2352, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_460 :
    b6tm_00abb_evBoxOk 6 ⟨2352, 2353, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_461 :
    b6tm_00abb_evBoxOk 6 ⟨2353, 2354, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_462 :
    b6tm_00abb_evBoxOk 6 ⟨2354, 2355, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_463 :
    b6tm_00abb_evBoxOk 6 ⟨2355, 2356, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_464 :
    b6tm_00abb_evBoxOk 6 ⟨2356, 2357, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_465 :
    b6tm_00abb_evBoxOk 6 ⟨2357, 2358, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_466 :
    b6tm_00abb_evBoxOk 6 ⟨2358, 2359, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_467 :
    b6tm_00abb_evBoxOk 6 ⟨2359, 2360, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_468 :
    b6tm_00abb_evBoxOk 6 ⟨2360, 2361, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_469 :
    b6tm_00abb_evBoxOk 6 ⟨2361, 2362, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_470 :
    b6tm_00abb_evBoxOk 6 ⟨2362, 2363, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_471 :
    b6tm_00abb_evBoxOk 6 ⟨2363, 2364, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_472 :
    b6tm_00abb_evBoxOk 6 ⟨2364, 2365, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_473 :
    b6tm_00abb_evBoxOk 6 ⟨2365, 2366, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_474 :
    b6tm_00abb_evBoxOk 6 ⟨2366, 2367, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_475 :
    b6tm_00abb_evBoxOk 6 ⟨2367, 2368, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_476 :
    b6tm_00abb_evBoxOk 6 ⟨2368, 2369, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_477 :
    b6tm_00abb_evBoxOk 6 ⟨2369, 2370, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_478 :
    b6tm_00abb_evBoxOk 6 ⟨2370, 2371, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_479 :
    b6tm_00abb_evBoxOk 6 ⟨2371, 2372, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_480 :
    b6tm_00abb_evBoxOk 6 ⟨2372, 2373, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_481 :
    b6tm_00abb_evBoxOk 6 ⟨2373, 2374, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_482 :
    b6tm_00abb_evBoxOk 6 ⟨2374, 2375, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_483 :
    b6tm_00abb_evBoxOk 6 ⟨2375, 2376, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_484 :
    b6tm_00abb_evBoxOk 6 ⟨2376, 2377, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_485 :
    b6tm_00abb_evBoxOk 6 ⟨2377, 2378, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_486 :
    b6tm_00abb_evBoxOk 6 ⟨2378, 2379, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_487 :
    b6tm_00abb_evBoxOk 6 ⟨2379, 2380, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_488 :
    b6tm_00abb_evBoxOk 6 ⟨2380, 2381, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_489 :
    b6tm_00abb_evBoxOk 6 ⟨2381, 2382, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_490 :
    b6tm_00abb_evBoxOk 6 ⟨2382, 2383, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_491 :
    b6tm_00abb_evBoxOk 6 ⟨2383, 2384, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_492 :
    b6tm_00abb_evBoxOk 6 ⟨2384, 2385, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_493 :
    b6tm_00abb_evBoxOk 6 ⟨2385, 2386, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_494 :
    b6tm_00abb_evBoxOk 6 ⟨2386, 2387, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_495 :
    b6tm_00abb_evBoxOk 6 ⟨2387, 2388, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_496 :
    b6tm_00abb_evBoxOk 6 ⟨2388, 2389, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_497 :
    b6tm_00abb_evBoxOk 6 ⟨2389, 2390, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_498 :
    b6tm_00abb_evBoxOk 6 ⟨2390, 2391, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_499 :
    b6tm_00abb_evBoxOk 6 ⟨2391, 2392, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_500 :
    b6tm_00abb_evBoxOk 6 ⟨2392, 2393, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_501 :
    b6tm_00abb_evBoxOk 6 ⟨2393, 2394, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_502 :
    b6tm_00abb_evBoxOk 6 ⟨2394, 2395, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_503 :
    b6tm_00abb_evBoxOk 6 ⟨2395, 2396, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_504 :
    b6tm_00abb_evBoxOk 6 ⟨2396, 2397, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_505 :
    b6tm_00abb_evBoxOk 6 ⟨2397, 2398, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_506 :
    b6tm_00abb_evBoxOk 6 ⟨2398, 2399, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_507 :
    b6tm_00abb_evBoxOk 6 ⟨2399, 2400, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_508 :
    b6tm_00abb_evBoxOk 6 ⟨2400, 2401, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_509 :
    b6tm_00abb_evBoxOk 6 ⟨2401, 2402, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_510 :
    b6tm_00abb_evBoxOk 6 ⟨2402, 2403, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_511 :
    b6tm_00abb_evBoxOk 6 ⟨2403, 2404, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_512 :
    b6tm_00abb_evBoxOk 6 ⟨2404, 2405, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_513 :
    b6tm_00abb_evBoxOk 6 ⟨2405, 2406, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_514 :
    b6tm_00abb_evBoxOk 6 ⟨2406, 2407, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_515 :
    b6tm_00abb_evBoxOk 6 ⟨2407, 2408, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_516 :
    b6tm_00abb_evBoxOk 6 ⟨2408, 2409, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_517 :
    b6tm_00abb_evBoxOk 6 ⟨2409, 2410, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_518 :
    b6tm_00abb_evBoxOk 6 ⟨2410, 2411, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_519 :
    b6tm_00abb_evBoxOk 6 ⟨2411, 2412, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_520 :
    b6tm_00abb_evBoxOk 6 ⟨2412, 2413, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_521 :
    b6tm_00abb_evBoxOk 6 ⟨2413, 2414, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_522 :
    b6tm_00abb_evBoxOk 6 ⟨2414, 2415, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_523 :
    b6tm_00abb_evBoxOk 6 ⟨2415, 2416, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_524 :
    b6tm_00abb_evBoxOk 6 ⟨2416, 2417, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_525 :
    b6tm_00abb_evBoxOk 6 ⟨2417, 2418, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_526 :
    b6tm_00abb_evBoxOk 6 ⟨2418, 2419, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_527 :
    b6tm_00abb_evBoxOk 6 ⟨2419, 2420, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_528 :
    b6tm_00abb_evBoxOk 6 ⟨2420, 2421, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_529 :
    b6tm_00abb_evBoxOk 6 ⟨2421, 2422, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_530 :
    b6tm_00abb_evBoxOk 6 ⟨2422, 2423, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_531 :
    b6tm_00abb_evBoxOk 6 ⟨2423, 2424, 256, 30, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_532 :
    b6tm_00abb_evBoxOk 6 ⟨4848, 4849, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_533 :
    b6tm_00abb_evBoxOk 6 ⟨4849, 4850, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_534 :
    b6tm_00abb_evBoxOk 6 ⟨4850, 4851, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_535 :
    b6tm_00abb_evBoxOk 6 ⟨4851, 4852, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_536 :
    b6tm_00abb_evBoxOk 6 ⟨4852, 4853, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_537 :
    b6tm_00abb_evBoxOk 6 ⟨4853, 4854, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_538 :
    b6tm_00abb_evBoxOk 6 ⟨4854, 4855, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_539 :
    b6tm_00abb_evBoxOk 6 ⟨4855, 4856, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_540 :
    b6tm_00abb_evBoxOk 6 ⟨4856, 4857, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_541 :
    b6tm_00abb_evBoxOk 6 ⟨4857, 4858, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_542 :
    b6tm_00abb_evBoxOk 6 ⟨4858, 4859, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_543 :
    b6tm_00abb_evBoxOk 6 ⟨4859, 4860, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_544 :
    b6tm_00abb_evBoxOk 6 ⟨4860, 4861, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_545 :
    b6tm_00abb_evBoxOk 6 ⟨4861, 4862, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_546 :
    b6tm_00abb_evBoxOk 6 ⟨4862, 4863, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_547 :
    b6tm_00abb_evBoxOk 6 ⟨4863, 4864, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_548 :
    b6tm_00abb_evBoxOk 6 ⟨4864, 4865, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_549 :
    b6tm_00abb_evBoxOk 6 ⟨4865, 4866, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_550 :
    b6tm_00abb_evBoxOk 6 ⟨4866, 4867, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_551 :
    b6tm_00abb_evBoxOk 6 ⟨4867, 4868, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_552 :
    b6tm_00abb_evBoxOk 6 ⟨4868, 4869, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_553 :
    b6tm_00abb_evBoxOk 6 ⟨4869, 4870, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_554 :
    b6tm_00abb_evBoxOk 6 ⟨4870, 4871, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_555 :
    b6tm_00abb_evBoxOk 6 ⟨4871, 4872, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_556 :
    b6tm_00abb_evBoxOk 6 ⟨4872, 4873, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_557 :
    b6tm_00abb_evBoxOk 6 ⟨4873, 4874, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_558 :
    b6tm_00abb_evBoxOk 6 ⟨4874, 4875, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_559 :
    b6tm_00abb_evBoxOk 6 ⟨4875, 4876, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_560 :
    b6tm_00abb_evBoxOk 6 ⟨4876, 4877, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_561 :
    b6tm_00abb_evBoxOk 6 ⟨4877, 4878, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_562 :
    b6tm_00abb_evBoxOk 6 ⟨4878, 4879, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_563 :
    b6tm_00abb_evBoxOk 6 ⟨4879, 4880, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_564 :
    b6tm_00abb_evBoxOk 6 ⟨4880, 4881, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_565 :
    b6tm_00abb_evBoxOk 6 ⟨4881, 4882, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_566 :
    b6tm_00abb_evBoxOk 6 ⟨4882, 4883, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_567 :
    b6tm_00abb_evBoxOk 6 ⟨4883, 4884, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_568 :
    b6tm_00abb_evBoxOk 6 ⟨4884, 4885, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_569 :
    b6tm_00abb_evBoxOk 6 ⟨4885, 4886, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_570 :
    b6tm_00abb_evBoxOk 6 ⟨2443, 2444, 256, 30, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_571 :
    b6tm_00abb_evBoxOk 6 ⟨2444, 2445, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_572 :
    b6tm_00abb_evBoxOk 6 ⟨2445, 2446, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_573 :
    b6tm_00abb_evBoxOk 6 ⟨2446, 2447, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_574 :
    b6tm_00abb_evBoxOk 6 ⟨2447, 2448, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_575 :
    b6tm_00abb_evBoxOk 6 ⟨2448, 2449, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_576 :
    b6tm_00abb_evBoxOk 6 ⟨2449, 2450, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_577 :
    b6tm_00abb_evBoxOk 6 ⟨2450, 2451, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_578 :
    b6tm_00abb_evBoxOk 6 ⟨2451, 2452, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_579 :
    b6tm_00abb_evBoxOk 6 ⟨2452, 2453, 256, 30, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_580 :
    b6tm_00abb_evBoxOk 6 ⟨2453, 2454, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_581 :
    b6tm_00abb_evBoxOk 6 ⟨2454, 2455, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_582 :
    b6tm_00abb_evBoxOk 6 ⟨2455, 2456, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_583 :
    b6tm_00abb_evBoxOk 6 ⟨2456, 2457, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_584 :
    b6tm_00abb_evBoxOk 6 ⟨2457, 2458, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_585 :
    b6tm_00abb_evBoxOk 6 ⟨2458, 2459, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_586 :
    b6tm_00abb_evBoxOk 6 ⟨2459, 2460, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_587 :
    b6tm_00abb_evBoxOk 6 ⟨2460, 2461, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_588 :
    b6tm_00abb_evBoxOk 6 ⟨2461, 2462, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_589 :
    b6tm_00abb_evBoxOk 6 ⟨2462, 2463, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_590 :
    b6tm_00abb_evBoxOk 6 ⟨2463, 2464, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_591 :
    b6tm_00abb_evBoxOk 6 ⟨2464, 2465, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_592 :
    b6tm_00abb_evBoxOk 6 ⟨2465, 2466, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_593 :
    b6tm_00abb_evBoxOk 6 ⟨2466, 2467, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_594 :
    b6tm_00abb_evBoxOk 6 ⟨2467, 2468, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_595 :
    b6tm_00abb_evBoxOk 6 ⟨2468, 2469, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_596 :
    b6tm_00abb_evBoxOk 6 ⟨2469, 2470, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_597 :
    b6tm_00abb_evBoxOk 6 ⟨2470, 2471, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_598 :
    b6tm_00abb_evBoxOk 6 ⟨2471, 2472, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_599 :
    b6tm_00abb_evBoxOk 6 ⟨2472, 2473, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_600 :
    b6tm_00abb_evBoxOk 6 ⟨2473, 2474, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_601 :
    b6tm_00abb_evBoxOk 6 ⟨2474, 2475, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_602 :
    b6tm_00abb_evBoxOk 6 ⟨2475, 2476, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_603 :
    b6tm_00abb_evBoxOk 6 ⟨2476, 2477, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_604 :
    b6tm_00abb_evBoxOk 6 ⟨2477, 2478, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_605 :
    b6tm_00abb_evBoxOk 6 ⟨2478, 2479, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_606 :
    b6tm_00abb_evBoxOk 6 ⟨2479, 2480, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_607 :
    b6tm_00abb_evBoxOk 6 ⟨2480, 2481, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_608 :
    b6tm_00abb_evBoxOk 6 ⟨2481, 2482, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_609 :
    b6tm_00abb_evBoxOk 6 ⟨2482, 2483, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_610 :
    b6tm_00abb_evBoxOk 6 ⟨2483, 2484, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_611 :
    b6tm_00abb_evBoxOk 6 ⟨2484, 2485, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_612 :
    b6tm_00abb_evBoxOk 6 ⟨2485, 2486, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_613 :
    b6tm_00abb_evBoxOk 6 ⟨2486, 2487, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_614 :
    b6tm_00abb_evBoxOk 6 ⟨2487, 2488, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_615 :
    b6tm_00abb_evBoxOk 6 ⟨2488, 2489, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_616 :
    b6tm_00abb_evBoxOk 6 ⟨2489, 2490, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_617 :
    b6tm_00abb_evBoxOk 6 ⟨2490, 2491, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_618 :
    b6tm_00abb_evBoxOk 6 ⟨2491, 2492, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_619 :
    b6tm_00abb_evBoxOk 6 ⟨2492, 2493, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_620 :
    b6tm_00abb_evBoxOk 6 ⟨2493, 2494, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_621 :
    b6tm_00abb_evBoxOk 6 ⟨2494, 2495, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_622 :
    b6tm_00abb_evBoxOk 6 ⟨2495, 2496, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_623 :
    b6tm_00abb_evBoxOk 6 ⟨2496, 2497, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_624 :
    b6tm_00abb_evBoxOk 6 ⟨2497, 2498, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_625 :
    b6tm_00abb_evBoxOk 6 ⟨2498, 2499, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_626 :
    b6tm_00abb_evBoxOk 6 ⟨2499, 2500, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_627 :
    b6tm_00abb_evBoxOk 6 ⟨2500, 2501, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_628 :
    b6tm_00abb_evBoxOk 6 ⟨2501, 2502, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_629 :
    b6tm_00abb_evBoxOk 6 ⟨2502, 2503, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_630 :
    b6tm_00abb_evBoxOk 6 ⟨2503, 2504, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_631 :
    b6tm_00abb_evBoxOk 6 ⟨2504, 2505, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_632 :
    b6tm_00abb_evBoxOk 6 ⟨2505, 2506, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_633 :
    b6tm_00abb_evBoxOk 6 ⟨2506, 2507, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_634 :
    b6tm_00abb_evBoxOk 6 ⟨2507, 2508, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_635 :
    b6tm_00abb_evBoxOk 6 ⟨2508, 2509, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_636 :
    b6tm_00abb_evBoxOk 6 ⟨2509, 2510, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_637 :
    b6tm_00abb_evBoxOk 6 ⟨2510, 2511, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_638 :
    b6tm_00abb_evBoxOk 6 ⟨2511, 2512, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_639 :
    b6tm_00abb_evBoxOk 6 ⟨2512, 2513, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_640 :
    b6tm_00abb_evBoxOk 6 ⟨2513, 2514, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_641 :
    b6tm_00abb_evBoxOk 6 ⟨2514, 2515, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_642 :
    b6tm_00abb_evBoxOk 6 ⟨2515, 2516, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_643 :
    b6tm_00abb_evBoxOk 6 ⟨2516, 2517, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_644 :
    b6tm_00abb_evBoxOk 6 ⟨2517, 2518, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_645 :
    b6tm_00abb_evBoxOk 6 ⟨2518, 2519, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_646 :
    b6tm_00abb_evBoxOk 6 ⟨2519, 2520, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_647 :
    b6tm_00abb_evBoxOk 6 ⟨2520, 2521, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_648 :
    b6tm_00abb_evBoxOk 6 ⟨2521, 2522, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_649 :
    b6tm_00abb_evBoxOk 6 ⟨2522, 2523, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_650 :
    b6tm_00abb_evBoxOk 6 ⟨2523, 2524, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_651 :
    b6tm_00abb_evBoxOk 6 ⟨2524, 2525, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_652 :
    b6tm_00abb_evBoxOk 6 ⟨2525, 2526, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_653 :
    b6tm_00abb_evBoxOk 6 ⟨2526, 2527, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_654 :
    b6tm_00abb_evBoxOk 6 ⟨2527, 2528, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_655 :
    b6tm_00abb_evBoxOk 6 ⟨2528, 2529, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_656 :
    b6tm_00abb_evBoxOk 6 ⟨2529, 2530, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_657 :
    b6tm_00abb_evBoxOk 6 ⟨2530, 2531, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_658 :
    b6tm_00abb_evBoxOk 6 ⟨2531, 2532, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_659 :
    b6tm_00abb_evBoxOk 6 ⟨2532, 2533, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_660 :
    b6tm_00abb_evBoxOk 6 ⟨2533, 2534, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_661 :
    b6tm_00abb_evBoxOk 6 ⟨2534, 2535, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_662 :
    b6tm_00abb_evBoxOk 6 ⟨2535, 2536, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_663 :
    b6tm_00abb_evBoxOk 6 ⟨2536, 2537, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_664 :
    b6tm_00abb_evBoxOk 6 ⟨2537, 2538, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_665 :
    b6tm_00abb_evBoxOk 6 ⟨2538, 2539, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_666 :
    b6tm_00abb_evBoxOk 6 ⟨2539, 2541, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_667 :
    b6tm_00abb_evBoxOk 6 ⟨2541, 2543, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_668 :
    b6tm_00abb_evBoxOk 6 ⟨2543, 2545, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_669 :
    b6tm_00abb_evBoxOk 6 ⟨2545, 2547, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_670 :
    b6tm_00abb_evBoxOk 6 ⟨2547, 2549, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_671 :
    b6tm_00abb_evBoxOk 6 ⟨2549, 2551, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_672 :
    b6tm_00abb_evBoxOk 6 ⟨2551, 2553, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_673 :
    b6tm_00abb_evBoxOk 6 ⟨2553, 2555, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_674 :
    b6tm_00abb_evBoxOk 6 ⟨2555, 2557, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_675 :
    b6tm_00abb_evBoxOk 6 ⟨2557, 2559, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_676 :
    b6tm_00abb_evBoxOk 6 ⟨2559, 2561, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_677 :
    b6tm_00abb_evBoxOk 6 ⟨2561, 2563, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_678 :
    b6tm_00abb_evBoxOk 6 ⟨2563, 2565, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_679 :
    b6tm_00abb_evBoxOk 6 ⟨2565, 2567, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_680 :
    b6tm_00abb_evBoxOk 6 ⟨2567, 2569, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_681 :
    b6tm_00abb_evBoxOk 6 ⟨2569, 2571, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_682 :
    b6tm_00abb_evBoxOk 6 ⟨2571, 2573, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_683 :
    b6tm_00abb_evBoxOk 6 ⟨2573, 2575, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_684 :
    b6tm_00abb_evBoxOk 6 ⟨2575, 2577, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_685 :
    b6tm_00abb_evBoxOk 6 ⟨2577, 2579, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_686 :
    b6tm_00abb_evBoxOk 6 ⟨2579, 2581, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_687 :
    b6tm_00abb_evBoxOk 6 ⟨2581, 2583, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_688 :
    b6tm_00abb_evBoxOk 6 ⟨2583, 2585, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_689 :
    b6tm_00abb_evBoxOk 6 ⟨2585, 2587, 256, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_690 :
    b6tm_00abb_evBoxOk 6 ⟨2587, 2589, 256, 25, 10, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_691 :
    b6tm_00abb_evBoxOk 6 ⟨2589, 2590, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_692 :
    b6tm_00abb_evBoxOk 6 ⟨2590, 2591, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_693 :
    b6tm_00abb_evBoxOk 6 ⟨2591, 2592, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_694 :
    b6tm_00abb_evBoxOk 6 ⟨2592, 2593, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_695 :
    b6tm_00abb_evBoxOk 6 ⟨2593, 2594, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_696 :
    b6tm_00abb_evBoxOk 6 ⟨2594, 2595, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_697 :
    b6tm_00abb_evBoxOk 6 ⟨2595, 2596, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_698 :
    b6tm_00abb_evBoxOk 6 ⟨2596, 2597, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_699 :
    b6tm_00abb_evBoxOk 6 ⟨2597, 2598, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_700 :
    b6tm_00abb_evBoxOk 6 ⟨2598, 2599, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_701 :
    b6tm_00abb_evBoxOk 6 ⟨2599, 2600, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_702 :
    b6tm_00abb_evBoxOk 6 ⟨2600, 2601, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_703 :
    b6tm_00abb_evBoxOk 6 ⟨2601, 2602, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_704 :
    b6tm_00abb_evBoxOk 6 ⟨2602, 2603, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_705 :
    b6tm_00abb_evBoxOk 6 ⟨2603, 2604, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_706 :
    b6tm_00abb_evBoxOk 6 ⟨2604, 2605, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_707 :
    b6tm_00abb_evBoxOk 6 ⟨2605, 2606, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_708 :
    b6tm_00abb_evBoxOk 6 ⟨2606, 2607, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_709 :
    b6tm_00abb_evBoxOk 6 ⟨2607, 2608, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_710 :
    b6tm_00abb_evBoxOk 6 ⟨2608, 2609, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_711 :
    b6tm_00abb_evBoxOk 6 ⟨2609, 2610, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_712 :
    b6tm_00abb_evBoxOk 6 ⟨2610, 2611, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_713 :
    b6tm_00abb_evBoxOk 6 ⟨2611, 2612, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_714 :
    b6tm_00abb_evBoxOk 6 ⟨2612, 2613, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_715 :
    b6tm_00abb_evBoxOk 6 ⟨2613, 2614, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_716 :
    b6tm_00abb_evBoxOk 6 ⟨2614, 2615, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_717 :
    b6tm_00abb_evBoxOk 6 ⟨2615, 2616, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_718 :
    b6tm_00abb_evBoxOk 6 ⟨2616, 2617, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_719 :
    b6tm_00abb_evBoxOk 6 ⟨2617, 2618, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_720 :
    b6tm_00abb_evBoxOk 6 ⟨2618, 2619, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_721 :
    b6tm_00abb_evBoxOk 6 ⟨2619, 2620, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_722 :
    b6tm_00abb_evBoxOk 6 ⟨2620, 2621, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_723 :
    b6tm_00abb_evBoxOk 6 ⟨2621, 2622, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_724 :
    b6tm_00abb_evBoxOk 6 ⟨2622, 2623, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_725 :
    b6tm_00abb_evBoxOk 6 ⟨2623, 2624, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_726 :
    b6tm_00abb_evBoxOk 6 ⟨2624, 2625, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_727 :
    b6tm_00abb_evBoxOk 6 ⟨2625, 2626, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_728 :
    b6tm_00abb_evBoxOk 6 ⟨2626, 2627, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_729 :
    b6tm_00abb_evBoxOk 6 ⟨2627, 2628, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_730 :
    b6tm_00abb_evBoxOk 6 ⟨2628, 2629, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_731 :
    b6tm_00abb_evBoxOk 6 ⟨2629, 2630, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_732 :
    b6tm_00abb_evBoxOk 6 ⟨2630, 2631, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_733 :
    b6tm_00abb_evBoxOk 6 ⟨2631, 2632, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_734 :
    b6tm_00abb_evBoxOk 6 ⟨2632, 2633, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_735 :
    b6tm_00abb_evBoxOk 6 ⟨2633, 2634, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_736 :
    b6tm_00abb_evBoxOk 6 ⟨2634, 2635, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_737 :
    b6tm_00abb_evBoxOk 6 ⟨2635, 2636, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_738 :
    b6tm_00abb_evBoxOk 6 ⟨2636, 2637, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_739 :
    b6tm_00abb_evBoxOk 6 ⟨2637, 2638, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_740 :
    b6tm_00abb_evBoxOk 6 ⟨2638, 2639, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_741 :
    b6tm_00abb_evBoxOk 6 ⟨2639, 2640, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_742 :
    b6tm_00abb_evBoxOk 6 ⟨2640, 2641, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_743 :
    b6tm_00abb_evBoxOk 6 ⟨2641, 2642, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_744 :
    b6tm_00abb_evBoxOk 6 ⟨2642, 2643, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_745 :
    b6tm_00abb_evBoxOk 6 ⟨2643, 2644, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_746 :
    b6tm_00abb_evBoxOk 6 ⟨2644, 2645, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_747 :
    b6tm_00abb_evBoxOk 6 ⟨2645, 2646, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_748 :
    b6tm_00abb_evBoxOk 6 ⟨2646, 2647, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_749 :
    b6tm_00abb_evBoxOk 6 ⟨2647, 2648, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_750 :
    b6tm_00abb_evBoxOk 6 ⟨2648, 2649, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_751 :
    b6tm_00abb_evBoxOk 6 ⟨2649, 2650, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_752 :
    b6tm_00abb_evBoxOk 6 ⟨2650, 2651, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_753 :
    b6tm_00abb_evBoxOk 6 ⟨2651, 2652, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_754 :
    b6tm_00abb_evBoxOk 6 ⟨2652, 2653, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_755 :
    b6tm_00abb_evBoxOk 6 ⟨2653, 2654, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_756 :
    b6tm_00abb_evBoxOk 6 ⟨2654, 2655, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_757 :
    b6tm_00abb_evBoxOk 6 ⟨2655, 2656, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_758 :
    b6tm_00abb_evBoxOk 6 ⟨2656, 2657, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_759 :
    b6tm_00abb_evBoxOk 6 ⟨2657, 2658, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_760 :
    b6tm_00abb_evBoxOk 6 ⟨2658, 2659, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_761 :
    b6tm_00abb_evBoxOk 6 ⟨2659, 2660, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_762 :
    b6tm_00abb_evBoxOk 6 ⟨2660, 2661, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_763 :
    b6tm_00abb_evBoxOk 6 ⟨2661, 2662, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_764 :
    b6tm_00abb_evBoxOk 6 ⟨2662, 2663, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_765 :
    b6tm_00abb_evBoxOk 6 ⟨2663, 2664, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_766 :
    b6tm_00abb_evBoxOk 6 ⟨2664, 2665, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_767 :
    b6tm_00abb_evBoxOk 6 ⟨2665, 2666, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_768 :
    b6tm_00abb_evBoxOk 6 ⟨2666, 2667, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_769 :
    b6tm_00abb_evBoxOk 6 ⟨2667, 2668, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_770 :
    b6tm_00abb_evBoxOk 6 ⟨2668, 2669, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_771 :
    b6tm_00abb_evBoxOk 6 ⟨2669, 2670, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_772 :
    b6tm_00abb_evBoxOk 6 ⟨2670, 2671, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_773 :
    b6tm_00abb_evBoxOk 6 ⟨2671, 2672, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_774 :
    b6tm_00abb_evBoxOk 6 ⟨2672, 2673, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_775 :
    b6tm_00abb_evBoxOk 6 ⟨2673, 2674, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_776 :
    b6tm_00abb_evBoxOk 6 ⟨2674, 2675, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_777 :
    b6tm_00abb_evBoxOk 6 ⟨2675, 2676, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_778 :
    b6tm_00abb_evBoxOk 6 ⟨2676, 2677, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_779 :
    b6tm_00abb_evBoxOk 6 ⟨2677, 2678, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_780 :
    b6tm_00abb_evBoxOk 6 ⟨2678, 2679, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_781 :
    b6tm_00abb_evBoxOk 6 ⟨2679, 2680, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_782 :
    b6tm_00abb_evBoxOk 6 ⟨2680, 2681, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_783 :
    b6tm_00abb_evBoxOk 6 ⟨2681, 2682, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_784 :
    b6tm_00abb_evBoxOk 6 ⟨2682, 2683, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_785 :
    b6tm_00abb_evBoxOk 6 ⟨2683, 2684, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_786 :
    b6tm_00abb_evBoxOk 6 ⟨2684, 2685, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_787 :
    b6tm_00abb_evBoxOk 6 ⟨2685, 2686, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_788 :
    b6tm_00abb_evBoxOk 6 ⟨2686, 2687, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_789 :
    b6tm_00abb_evBoxOk 6 ⟨2687, 2688, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_790 :
    b6tm_00abb_evBoxOk 6 ⟨2688, 2689, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_791 :
    b6tm_00abb_evBoxOk 6 ⟨2689, 2690, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_792 :
    b6tm_00abb_evBoxOk 6 ⟨2690, 2691, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_793 :
    b6tm_00abb_evBoxOk 6 ⟨2691, 2692, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_794 :
    b6tm_00abb_evBoxOk 6 ⟨2692, 2693, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_795 :
    b6tm_00abb_evBoxOk 6 ⟨2693, 2694, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_796 :
    b6tm_00abb_evBoxOk 6 ⟨2694, 2695, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_797 :
    b6tm_00abb_evBoxOk 6 ⟨2695, 2696, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_798 :
    b6tm_00abb_evBoxOk 6 ⟨2696, 2697, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_799 :
    b6tm_00abb_evBoxOk 6 ⟨2697, 2698, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_800 :
    b6tm_00abb_evBoxOk 6 ⟨2698, 2699, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_801 :
    b6tm_00abb_evBoxOk 6 ⟨2699, 2700, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_802 :
    b6tm_00abb_evBoxOk 6 ⟨2700, 2701, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_803 :
    b6tm_00abb_evBoxOk 6 ⟨2701, 2702, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_804 :
    b6tm_00abb_evBoxOk 6 ⟨2702, 2703, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_805 :
    b6tm_00abb_evBoxOk 6 ⟨2703, 2704, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_806 :
    b6tm_00abb_evBoxOk 6 ⟨2704, 2705, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_807 :
    b6tm_00abb_evBoxOk 6 ⟨2705, 2706, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_808 :
    b6tm_00abb_evBoxOk 6 ⟨2706, 2707, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_809 :
    b6tm_00abb_evBoxOk 6 ⟨2707, 2708, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_810 :
    b6tm_00abb_evBoxOk 6 ⟨2708, 2709, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_811 :
    b6tm_00abb_evBoxOk 6 ⟨2709, 2710, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_812 :
    b6tm_00abb_evBoxOk 6 ⟨2710, 2711, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_813 :
    b6tm_00abb_evBoxOk 6 ⟨2711, 2712, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_814 :
    b6tm_00abb_evBoxOk 6 ⟨2712, 2713, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_815 :
    b6tm_00abb_evBoxOk 6 ⟨2713, 2714, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_816 :
    b6tm_00abb_evBoxOk 6 ⟨2714, 2715, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_817 :
    b6tm_00abb_evBoxOk 6 ⟨2715, 2716, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_818 :
    b6tm_00abb_evBoxOk 6 ⟨2716, 2717, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_819 :
    b6tm_00abb_evBoxOk 6 ⟨2717, 2718, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_820 :
    b6tm_00abb_evBoxOk 6 ⟨2718, 2719, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_821 :
    b6tm_00abb_evBoxOk 6 ⟨2719, 2720, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_822 :
    b6tm_00abb_evBoxOk 6 ⟨2720, 2721, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_823 :
    b6tm_00abb_evBoxOk 6 ⟨2721, 2722, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_824 :
    b6tm_00abb_evBoxOk 6 ⟨2722, 2723, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_825 :
    b6tm_00abb_evBoxOk 6 ⟨2723, 2724, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_826 :
    b6tm_00abb_evBoxOk 6 ⟨2724, 2725, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_827 :
    b6tm_00abb_evBoxOk 6 ⟨2725, 2726, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_828 :
    b6tm_00abb_evBoxOk 6 ⟨2726, 2727, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_829 :
    b6tm_00abb_evBoxOk 6 ⟨2727, 2728, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_830 :
    b6tm_00abb_evBoxOk 6 ⟨2728, 2729, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_831 :
    b6tm_00abb_evBoxOk 6 ⟨2729, 2730, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_832 :
    b6tm_00abb_evBoxOk 6 ⟨2730, 2731, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_833 :
    b6tm_00abb_evBoxOk 6 ⟨2731, 2732, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_834 :
    b6tm_00abb_evBoxOk 6 ⟨2732, 2733, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_835 :
    b6tm_00abb_evBoxOk 6 ⟨2733, 2734, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_836 :
    b6tm_00abb_evBoxOk 6 ⟨2734, 2735, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_837 :
    b6tm_00abb_evBoxOk 6 ⟨2735, 2736, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_838 :
    b6tm_00abb_evBoxOk 6 ⟨2736, 2737, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_839 :
    b6tm_00abb_evBoxOk 6 ⟨2737, 2738, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_840 :
    b6tm_00abb_evBoxOk 6 ⟨2738, 2739, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_841 :
    b6tm_00abb_evBoxOk 6 ⟨2739, 2740, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_842 :
    b6tm_00abb_evBoxOk 6 ⟨2740, 2741, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_843 :
    b6tm_00abb_evBoxOk 6 ⟨2741, 2742, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_844 :
    b6tm_00abb_evBoxOk 6 ⟨2742, 2743, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_845 :
    b6tm_00abb_evBoxOk 6 ⟨2743, 2744, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_846 :
    b6tm_00abb_evBoxOk 6 ⟨2744, 2745, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_847 :
    b6tm_00abb_evBoxOk 6 ⟨2745, 2746, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_848 :
    b6tm_00abb_evBoxOk 6 ⟨2746, 2747, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_849 :
    b6tm_00abb_evBoxOk 6 ⟨2747, 2748, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_850 :
    b6tm_00abb_evBoxOk 6 ⟨2748, 2749, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_851 :
    b6tm_00abb_evBoxOk 6 ⟨2749, 2750, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_852 :
    b6tm_00abb_evBoxOk 6 ⟨2750, 2751, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_853 :
    b6tm_00abb_evBoxOk 6 ⟨2751, 2752, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_854 :
    b6tm_00abb_evBoxOk 6 ⟨2752, 2753, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_855 :
    b6tm_00abb_evBoxOk 6 ⟨2753, 2754, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_856 :
    b6tm_00abb_evBoxOk 6 ⟨2754, 2755, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_857 :
    b6tm_00abb_evBoxOk 6 ⟨2755, 2756, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_858 :
    b6tm_00abb_evBoxOk 6 ⟨2756, 2757, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_859 :
    b6tm_00abb_evBoxOk 6 ⟨2757, 2758, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_860 :
    b6tm_00abb_evBoxOk 6 ⟨2758, 2759, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_861 :
    b6tm_00abb_evBoxOk 6 ⟨2759, 2760, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_862 :
    b6tm_00abb_evBoxOk 6 ⟨2760, 2761, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_863 :
    b6tm_00abb_evBoxOk 6 ⟨2761, 2762, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_864 :
    b6tm_00abb_evBoxOk 6 ⟨2762, 2763, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_865 :
    b6tm_00abb_evBoxOk 6 ⟨2763, 2764, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_866 :
    b6tm_00abb_evBoxOk 6 ⟨2764, 2765, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_867 :
    b6tm_00abb_evBoxOk 6 ⟨2765, 2766, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_868 :
    b6tm_00abb_evBoxOk 6 ⟨2766, 2767, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_869 :
    b6tm_00abb_evBoxOk 6 ⟨2767, 2768, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_870 :
    b6tm_00abb_evBoxOk 6 ⟨2768, 2769, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_871 :
    b6tm_00abb_evBoxOk 6 ⟨2769, 2770, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_872 :
    b6tm_00abb_evBoxOk 6 ⟨2770, 2771, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_873 :
    b6tm_00abb_evBoxOk 6 ⟨2771, 2772, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_874 :
    b6tm_00abb_evBoxOk 6 ⟨2772, 2773, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_875 :
    b6tm_00abb_evBoxOk 6 ⟨2773, 2774, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_876 :
    b6tm_00abb_evBoxOk 6 ⟨2774, 2775, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_877 :
    b6tm_00abb_evBoxOk 6 ⟨2775, 2776, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_878 :
    b6tm_00abb_evBoxOk 6 ⟨2776, 2777, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_879 :
    b6tm_00abb_evBoxOk 6 ⟨2777, 2778, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_880 :
    b6tm_00abb_evBoxOk 6 ⟨2778, 2779, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_881 :
    b6tm_00abb_evBoxOk 6 ⟨2779, 2780, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_882 :
    b6tm_00abb_evBoxOk 6 ⟨2780, 2781, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_883 :
    b6tm_00abb_evBoxOk 6 ⟨2781, 2782, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_884 :
    b6tm_00abb_evBoxOk 6 ⟨2782, 2783, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_885 :
    b6tm_00abb_evBoxOk 6 ⟨2783, 2784, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_886 :
    b6tm_00abb_evBoxOk 6 ⟨2784, 2785, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_887 :
    b6tm_00abb_evBoxOk 6 ⟨2785, 2786, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_888 :
    b6tm_00abb_evBoxOk 6 ⟨2786, 2787, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_889 :
    b6tm_00abb_evBoxOk 6 ⟨2787, 2788, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_890 :
    b6tm_00abb_evBoxOk 6 ⟨2788, 2789, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_891 :
    b6tm_00abb_evBoxOk 6 ⟨2789, 2790, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_892 :
    b6tm_00abb_evBoxOk 6 ⟨2790, 2791, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_893 :
    b6tm_00abb_evBoxOk 6 ⟨2791, 2792, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_894 :
    b6tm_00abb_evBoxOk 6 ⟨2792, 2793, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_895 :
    b6tm_00abb_evBoxOk 6 ⟨2793, 2794, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_896 :
    b6tm_00abb_evBoxOk 6 ⟨2794, 2795, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_897 :
    b6tm_00abb_evBoxOk 6 ⟨2795, 2796, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_898 :
    b6tm_00abb_evBoxOk 6 ⟨2796, 2797, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_899 :
    b6tm_00abb_evBoxOk 6 ⟨2797, 2798, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_900 :
    b6tm_00abb_evBoxOk 6 ⟨2798, 2799, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_901 :
    b6tm_00abb_evBoxOk 6 ⟨2799, 2800, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_902 :
    b6tm_00abb_evBoxOk 6 ⟨2800, 2801, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_903 :
    b6tm_00abb_evBoxOk 6 ⟨2801, 2802, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_904 :
    b6tm_00abb_evBoxOk 6 ⟨2802, 2803, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_905 :
    b6tm_00abb_evBoxOk 6 ⟨2803, 2804, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_906 :
    b6tm_00abb_evBoxOk 6 ⟨2804, 2805, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_907 :
    b6tm_00abb_evBoxOk 6 ⟨2805, 2806, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_908 :
    b6tm_00abb_evBoxOk 6 ⟨2806, 2807, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_909 :
    b6tm_00abb_evBoxOk 6 ⟨2807, 2808, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_910 :
    b6tm_00abb_evBoxOk 6 ⟨2808, 2809, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_911 :
    b6tm_00abb_evBoxOk 6 ⟨2809, 2810, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_912 :
    b6tm_00abb_evBoxOk 6 ⟨2810, 2811, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_913 :
    b6tm_00abb_evBoxOk 6 ⟨2811, 2812, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_914 :
    b6tm_00abb_evBoxOk 6 ⟨2812, 2813, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_915 :
    b6tm_00abb_evBoxOk 6 ⟨2813, 2814, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_916 :
    b6tm_00abb_evBoxOk 6 ⟨2814, 2815, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_917 :
    b6tm_00abb_evBoxOk 6 ⟨2815, 2816, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_918 :
    b6tm_00abb_evBoxOk 6 ⟨2816, 2817, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_919 :
    b6tm_00abb_evBoxOk 6 ⟨2817, 2818, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_920 :
    b6tm_00abb_evBoxOk 6 ⟨2818, 2819, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_921 :
    b6tm_00abb_evBoxOk 6 ⟨2819, 2820, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_922 :
    b6tm_00abb_evBoxOk 6 ⟨2820, 2821, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_923 :
    b6tm_00abb_evBoxOk 6 ⟨2821, 2822, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_924 :
    b6tm_00abb_evBoxOk 6 ⟨2822, 2823, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_925 :
    b6tm_00abb_evBoxOk 6 ⟨2823, 2824, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_926 :
    b6tm_00abb_evBoxOk 6 ⟨2824, 2825, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_927 :
    b6tm_00abb_evBoxOk 6 ⟨2825, 2826, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_928 :
    b6tm_00abb_evBoxOk 6 ⟨2826, 2827, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_929 :
    b6tm_00abb_evBoxOk 6 ⟨2827, 2828, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_930 :
    b6tm_00abb_evBoxOk 6 ⟨2828, 2829, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_931 :
    b6tm_00abb_evBoxOk 6 ⟨2829, 2830, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_932 :
    b6tm_00abb_evBoxOk 6 ⟨2830, 2831, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_933 :
    b6tm_00abb_evBoxOk 6 ⟨2831, 2832, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_934 :
    b6tm_00abb_evBoxOk 6 ⟨2832, 2833, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_935 :
    b6tm_00abb_evBoxOk 6 ⟨2833, 2834, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_936 :
    b6tm_00abb_evBoxOk 6 ⟨2834, 2835, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_937 :
    b6tm_00abb_evBoxOk 6 ⟨2835, 2836, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_938 :
    b6tm_00abb_evBoxOk 6 ⟨2836, 2837, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_939 :
    b6tm_00abb_evBoxOk 6 ⟨2837, 2838, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_940 :
    b6tm_00abb_evBoxOk 6 ⟨2838, 2839, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_941 :
    b6tm_00abb_evBoxOk 6 ⟨2839, 2840, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_942 :
    b6tm_00abb_evBoxOk 6 ⟨2840, 2841, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_943 :
    b6tm_00abb_evBoxOk 6 ⟨2841, 2842, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_944 :
    b6tm_00abb_evBoxOk 6 ⟨2842, 2843, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_945 :
    b6tm_00abb_evBoxOk 6 ⟨2843, 2844, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_946 :
    b6tm_00abb_evBoxOk 6 ⟨2844, 2845, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_947 :
    b6tm_00abb_evBoxOk 6 ⟨2845, 2846, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_948 :
    b6tm_00abb_evBoxOk 6 ⟨2846, 2847, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_949 :
    b6tm_00abb_evBoxOk 6 ⟨2847, 2848, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_950 :
    b6tm_00abb_evBoxOk 6 ⟨2848, 2849, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_951 :
    b6tm_00abb_evBoxOk 6 ⟨2849, 2850, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_952 :
    b6tm_00abb_evBoxOk 6 ⟨2850, 2851, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_953 :
    b6tm_00abb_evBoxOk 6 ⟨2851, 2852, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_954 :
    b6tm_00abb_evBoxOk 6 ⟨2852, 2853, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_955 :
    b6tm_00abb_evBoxOk 6 ⟨2853, 2854, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_956 :
    b6tm_00abb_evBoxOk 6 ⟨2854, 2855, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_957 :
    b6tm_00abb_evBoxOk 6 ⟨2855, 2856, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_958 :
    b6tm_00abb_evBoxOk 6 ⟨2856, 2857, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_959 :
    b6tm_00abb_evBoxOk 6 ⟨2857, 2858, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_960 :
    b6tm_00abb_evBoxOk 6 ⟨2858, 2859, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_961 :
    b6tm_00abb_evBoxOk 6 ⟨2859, 2860, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_962 :
    b6tm_00abb_evBoxOk 6 ⟨2860, 2861, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_963 :
    b6tm_00abb_evBoxOk 6 ⟨2861, 2862, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_964 :
    b6tm_00abb_evBoxOk 6 ⟨2862, 2863, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_965 :
    b6tm_00abb_evBoxOk 6 ⟨2863, 2864, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_966 :
    b6tm_00abb_evBoxOk 6 ⟨2864, 2865, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_967 :
    b6tm_00abb_evBoxOk 6 ⟨2865, 2866, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_968 :
    b6tm_00abb_evBoxOk 6 ⟨2866, 2867, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_969 :
    b6tm_00abb_evBoxOk 6 ⟨2867, 2868, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_970 :
    b6tm_00abb_evBoxOk 6 ⟨2868, 2869, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_971 :
    b6tm_00abb_evBoxOk 6 ⟨2869, 2870, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_972 :
    b6tm_00abb_evBoxOk 6 ⟨2870, 2871, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_973 :
    b6tm_00abb_evBoxOk 6 ⟨2871, 2872, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_974 :
    b6tm_00abb_evBoxOk 6 ⟨2872, 2873, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_975 :
    b6tm_00abb_evBoxOk 6 ⟨2873, 2874, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_976 :
    b6tm_00abb_evBoxOk 6 ⟨2874, 2875, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_977 :
    b6tm_00abb_evBoxOk 6 ⟨2875, 2876, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_978 :
    b6tm_00abb_evBoxOk 6 ⟨2876, 2877, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_979 :
    b6tm_00abb_evBoxOk 6 ⟨2877, 2878, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_980 :
    b6tm_00abb_evBoxOk 6 ⟨2878, 2879, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_981 :
    b6tm_00abb_evBoxOk 6 ⟨2879, 2880, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_982 :
    b6tm_00abb_evBoxOk 6 ⟨2880, 2881, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_983 :
    b6tm_00abb_evBoxOk 6 ⟨2881, 2882, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_984 :
    b6tm_00abb_evBoxOk 6 ⟨2882, 2883, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_985 :
    b6tm_00abb_evBoxOk 6 ⟨2883, 2884, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_986 :
    b6tm_00abb_evBoxOk 6 ⟨2884, 2885, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_987 :
    b6tm_00abb_evBoxOk 6 ⟨2885, 2886, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_988 :
    b6tm_00abb_evBoxOk 6 ⟨2886, 2887, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_989 :
    b6tm_00abb_evBoxOk 6 ⟨2887, 2888, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_990 :
    b6tm_00abb_evBoxOk 6 ⟨2888, 2889, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_991 :
    b6tm_00abb_evBoxOk 6 ⟨2889, 2890, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_992 :
    b6tm_00abb_evBoxOk 6 ⟨2890, 2891, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_993 :
    b6tm_00abb_evBoxOk 6 ⟨2891, 2892, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_994 :
    b6tm_00abb_evBoxOk 6 ⟨2892, 2893, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_995 :
    b6tm_00abb_evBoxOk 6 ⟨2893, 2894, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_996 :
    b6tm_00abb_evBoxOk 6 ⟨2894, 2895, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_997 :
    b6tm_00abb_evBoxOk 6 ⟨2895, 2896, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_998 :
    b6tm_00abb_evBoxOk 6 ⟨2896, 2897, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_999 :
    b6tm_00abb_evBoxOk 6 ⟨2897, 2898, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1000 :
    b6tm_00abb_evBoxOk 6 ⟨2898, 2899, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1001 :
    b6tm_00abb_evBoxOk 6 ⟨2899, 2900, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1002 :
    b6tm_00abb_evBoxOk 6 ⟨2900, 2901, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1003 :
    b6tm_00abb_evBoxOk 6 ⟨2901, 2902, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1004 :
    b6tm_00abb_evBoxOk 6 ⟨2902, 2903, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1005 :
    b6tm_00abb_evBoxOk 6 ⟨2903, 2904, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1006 :
    b6tm_00abb_evBoxOk 6 ⟨2904, 2905, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1007 :
    b6tm_00abb_evBoxOk 6 ⟨2905, 2906, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1008 :
    b6tm_00abb_evBoxOk 6 ⟨2906, 2907, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1009 :
    b6tm_00abb_evBoxOk 6 ⟨2907, 2908, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1010 :
    b6tm_00abb_evBoxOk 6 ⟨2908, 2909, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1011 :
    b6tm_00abb_evBoxOk 6 ⟨2909, 2910, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1012 :
    b6tm_00abb_evBoxOk 6 ⟨2910, 2911, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1013 :
    b6tm_00abb_evBoxOk 6 ⟨2911, 2912, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1014 :
    b6tm_00abb_evBoxOk 6 ⟨2912, 2913, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1015 :
    b6tm_00abb_evBoxOk 6 ⟨2913, 2914, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1016 :
    b6tm_00abb_evBoxOk 6 ⟨2914, 2915, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1017 :
    b6tm_00abb_evBoxOk 6 ⟨2915, 2916, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1018 :
    b6tm_00abb_evBoxOk 6 ⟨2916, 2917, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1019 :
    b6tm_00abb_evBoxOk 6 ⟨2917, 2918, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1020 :
    b6tm_00abb_evBoxOk 6 ⟨2918, 2919, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1021 :
    b6tm_00abb_evBoxOk 6 ⟨2919, 2920, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1022 :
    b6tm_00abb_evBoxOk 6 ⟨2920, 2921, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1023 :
    b6tm_00abb_evBoxOk 6 ⟨2921, 2922, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1024 :
    b6tm_00abb_evBoxOk 6 ⟨2922, 2923, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1025 :
    b6tm_00abb_evBoxOk 6 ⟨2923, 2924, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1026 :
    b6tm_00abb_evBoxOk 6 ⟨2924, 2925, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1027 :
    b6tm_00abb_evBoxOk 6 ⟨2925, 2926, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1028 :
    b6tm_00abb_evBoxOk 6 ⟨2926, 2927, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1029 :
    b6tm_00abb_evBoxOk 6 ⟨2927, 2928, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1030 :
    b6tm_00abb_evBoxOk 6 ⟨2928, 2929, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1031 :
    b6tm_00abb_evBoxOk 6 ⟨2929, 2930, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1032 :
    b6tm_00abb_evBoxOk 6 ⟨2930, 2931, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1033 :
    b6tm_00abb_evBoxOk 6 ⟨2931, 2932, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1034 :
    b6tm_00abb_evBoxOk 6 ⟨2932, 2933, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1035 :
    b6tm_00abb_evBoxOk 6 ⟨2933, 2934, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1036 :
    b6tm_00abb_evBoxOk 6 ⟨2934, 2935, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1037 :
    b6tm_00abb_evBoxOk 6 ⟨2935, 2936, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1038 :
    b6tm_00abb_evBoxOk 6 ⟨2936, 2937, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1039 :
    b6tm_00abb_evBoxOk 6 ⟨2937, 2938, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1040 :
    b6tm_00abb_evBoxOk 6 ⟨2938, 2939, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1041 :
    b6tm_00abb_evBoxOk 6 ⟨2939, 2940, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1042 :
    b6tm_00abb_evBoxOk 6 ⟨2940, 2941, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1043 :
    b6tm_00abb_evBoxOk 6 ⟨2941, 2942, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1044 :
    b6tm_00abb_evBoxOk 6 ⟨2942, 2943, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1045 :
    b6tm_00abb_evBoxOk 6 ⟨2943, 2944, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1046 :
    b6tm_00abb_evBoxOk 6 ⟨2944, 2945, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1047 :
    b6tm_00abb_evBoxOk 6 ⟨2945, 2946, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1048 :
    b6tm_00abb_evBoxOk 6 ⟨2946, 2947, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1049 :
    b6tm_00abb_evBoxOk 6 ⟨2947, 2948, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1050 :
    b6tm_00abb_evBoxOk 6 ⟨2948, 2949, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1051 :
    b6tm_00abb_evBoxOk 6 ⟨2949, 2950, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1052 :
    b6tm_00abb_evBoxOk 6 ⟨2950, 2951, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1053 :
    b6tm_00abb_evBoxOk 6 ⟨2951, 2952, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1054 :
    b6tm_00abb_evBoxOk 6 ⟨2952, 2953, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1055 :
    b6tm_00abb_evBoxOk 6 ⟨2953, 2954, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1056 :
    b6tm_00abb_evBoxOk 6 ⟨2954, 2955, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1057 :
    b6tm_00abb_evBoxOk 6 ⟨2955, 2956, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1058 :
    b6tm_00abb_evBoxOk 6 ⟨2956, 2957, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1059 :
    b6tm_00abb_evBoxOk 6 ⟨2957, 2958, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1060 :
    b6tm_00abb_evBoxOk 6 ⟨2958, 2959, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1061 :
    b6tm_00abb_evBoxOk 6 ⟨2959, 2960, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1062 :
    b6tm_00abb_evBoxOk 6 ⟨2960, 2961, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1063 :
    b6tm_00abb_evBoxOk 6 ⟨2961, 2962, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1064 :
    b6tm_00abb_evBoxOk 6 ⟨2962, 2963, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1065 :
    b6tm_00abb_evBoxOk 6 ⟨2963, 2964, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1066 :
    b6tm_00abb_evBoxOk 6 ⟨2964, 2965, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1067 :
    b6tm_00abb_evBoxOk 6 ⟨2965, 2966, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1068 :
    b6tm_00abb_evBoxOk 6 ⟨2966, 2967, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1069 :
    b6tm_00abb_evBoxOk 6 ⟨2967, 2968, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1070 :
    b6tm_00abb_evBoxOk 6 ⟨2968, 2969, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1071 :
    b6tm_00abb_evBoxOk 6 ⟨2969, 2970, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1072 :
    b6tm_00abb_evBoxOk 6 ⟨2970, 2971, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1073 :
    b6tm_00abb_evBoxOk 6 ⟨2971, 2972, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1074 :
    b6tm_00abb_evBoxOk 6 ⟨2972, 2973, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1075 :
    b6tm_00abb_evBoxOk 6 ⟨2973, 2974, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1076 :
    b6tm_00abb_evBoxOk 6 ⟨2974, 2975, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1077 :
    b6tm_00abb_evBoxOk 6 ⟨2975, 2976, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1078 :
    b6tm_00abb_evBoxOk 6 ⟨2976, 2977, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1079 :
    b6tm_00abb_evBoxOk 6 ⟨2977, 2978, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1080 :
    b6tm_00abb_evBoxOk 6 ⟨2978, 2979, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1081 :
    b6tm_00abb_evBoxOk 6 ⟨2979, 2980, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1082 :
    b6tm_00abb_evBoxOk 6 ⟨2980, 2981, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1083 :
    b6tm_00abb_evBoxOk 6 ⟨2981, 2982, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1084 :
    b6tm_00abb_evBoxOk 6 ⟨2982, 2983, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1085 :
    b6tm_00abb_evBoxOk 6 ⟨2983, 2984, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1086 :
    b6tm_00abb_evBoxOk 6 ⟨2984, 2985, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1087 :
    b6tm_00abb_evBoxOk 6 ⟨2985, 2986, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1088 :
    b6tm_00abb_evBoxOk 6 ⟨2986, 2987, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1089 :
    b6tm_00abb_evBoxOk 6 ⟨2987, 2988, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1090 :
    b6tm_00abb_evBoxOk 6 ⟨2988, 2989, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1091 :
    b6tm_00abb_evBoxOk 6 ⟨2989, 2990, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1092 :
    b6tm_00abb_evBoxOk 6 ⟨2990, 2991, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1093 :
    b6tm_00abb_evBoxOk 6 ⟨2991, 2992, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1094 :
    b6tm_00abb_evBoxOk 6 ⟨2992, 2993, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1095 :
    b6tm_00abb_evBoxOk 6 ⟨2993, 2994, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1096 :
    b6tm_00abb_evBoxOk 6 ⟨2994, 2995, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1097 :
    b6tm_00abb_evBoxOk 6 ⟨2995, 2996, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1098 :
    b6tm_00abb_evBoxOk 6 ⟨2996, 2997, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1099 :
    b6tm_00abb_evBoxOk 6 ⟨2997, 2998, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1100 :
    b6tm_00abb_evBoxOk 6 ⟨2998, 2999, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1101 :
    b6tm_00abb_evBoxOk 6 ⟨2999, 3000, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1102 :
    b6tm_00abb_evBoxOk 6 ⟨3000, 3001, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1103 :
    b6tm_00abb_evBoxOk 6 ⟨3001, 3002, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1104 :
    b6tm_00abb_evBoxOk 6 ⟨3002, 3003, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1105 :
    b6tm_00abb_evBoxOk 6 ⟨3003, 3004, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1106 :
    b6tm_00abb_evBoxOk 6 ⟨3004, 3005, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1107 :
    b6tm_00abb_evBoxOk 6 ⟨3005, 3006, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1108 :
    b6tm_00abb_evBoxOk 6 ⟨3006, 3007, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1109 :
    b6tm_00abb_evBoxOk 6 ⟨3007, 3008, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1110 :
    b6tm_00abb_evBoxOk 6 ⟨3008, 3009, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1111 :
    b6tm_00abb_evBoxOk 6 ⟨3009, 3010, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1112 :
    b6tm_00abb_evBoxOk 6 ⟨3010, 3011, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1113 :
    b6tm_00abb_evBoxOk 6 ⟨3011, 3012, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1114 :
    b6tm_00abb_evBoxOk 6 ⟨3012, 3013, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1115 :
    b6tm_00abb_evBoxOk 6 ⟨3013, 3014, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1116 :
    b6tm_00abb_evBoxOk 6 ⟨3014, 3015, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1117 :
    b6tm_00abb_evBoxOk 6 ⟨3015, 3016, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1118 :
    b6tm_00abb_evBoxOk 6 ⟨3016, 3017, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1119 :
    b6tm_00abb_evBoxOk 6 ⟨3017, 3018, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1120 :
    b6tm_00abb_evBoxOk 6 ⟨3018, 3019, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1121 :
    b6tm_00abb_evBoxOk 6 ⟨3019, 3020, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1122 :
    b6tm_00abb_evBoxOk 6 ⟨3020, 3021, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1123 :
    b6tm_00abb_evBoxOk 6 ⟨3021, 3022, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1124 :
    b6tm_00abb_evBoxOk 6 ⟨3022, 3023, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1125 :
    b6tm_00abb_evBoxOk 6 ⟨3023, 3024, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1126 :
    b6tm_00abb_evBoxOk 6 ⟨3024, 3025, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1127 :
    b6tm_00abb_evBoxOk 6 ⟨3025, 3026, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1128 :
    b6tm_00abb_evBoxOk 6 ⟨3026, 3027, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1129 :
    b6tm_00abb_evBoxOk 6 ⟨3027, 3028, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1130 :
    b6tm_00abb_evBoxOk 6 ⟨3028, 3029, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1131 :
    b6tm_00abb_evBoxOk 6 ⟨3029, 3030, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1132 :
    b6tm_00abb_evBoxOk 6 ⟨3030, 3031, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1133 :
    b6tm_00abb_evBoxOk 6 ⟨3031, 3032, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1134 :
    b6tm_00abb_evBoxOk 6 ⟨3032, 3033, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1135 :
    b6tm_00abb_evBoxOk 6 ⟨3033, 3034, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1136 :
    b6tm_00abb_evBoxOk 6 ⟨3034, 3035, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1137 :
    b6tm_00abb_evBoxOk 6 ⟨3035, 3036, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1138 :
    b6tm_00abb_evBoxOk 6 ⟨3036, 3037, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1139 :
    b6tm_00abb_evBoxOk 6 ⟨3037, 3038, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1140 :
    b6tm_00abb_evBoxOk 6 ⟨3038, 3039, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1141 :
    b6tm_00abb_evBoxOk 6 ⟨3039, 3040, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1142 :
    b6tm_00abb_evBoxOk 6 ⟨3040, 3041, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1143 :
    b6tm_00abb_evBoxOk 6 ⟨3041, 3042, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1144 :
    b6tm_00abb_evBoxOk 6 ⟨3042, 3043, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1145 :
    b6tm_00abb_evBoxOk 6 ⟨3043, 3044, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1146 :
    b6tm_00abb_evBoxOk 6 ⟨3044, 3045, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1147 :
    b6tm_00abb_evBoxOk 6 ⟨3045, 3046, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1148 :
    b6tm_00abb_evBoxOk 6 ⟨3046, 3047, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1149 :
    b6tm_00abb_evBoxOk 6 ⟨3047, 3048, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1150 :
    b6tm_00abb_evBoxOk 6 ⟨3048, 3049, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1151 :
    b6tm_00abb_evBoxOk 6 ⟨3049, 3050, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1152 :
    b6tm_00abb_evBoxOk 6 ⟨3050, 3051, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1153 :
    b6tm_00abb_evBoxOk 6 ⟨3051, 3052, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1154 :
    b6tm_00abb_evBoxOk 6 ⟨3052, 3053, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1155 :
    b6tm_00abb_evBoxOk 6 ⟨3053, 3054, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1156 :
    b6tm_00abb_evBoxOk 6 ⟨3054, 3055, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1157 :
    b6tm_00abb_evBoxOk 6 ⟨3055, 3056, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1158 :
    b6tm_00abb_evBoxOk 6 ⟨3056, 3057, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1159 :
    b6tm_00abb_evBoxOk 6 ⟨3057, 3058, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1160 :
    b6tm_00abb_evBoxOk 6 ⟨3058, 3059, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1161 :
    b6tm_00abb_evBoxOk 6 ⟨3059, 3060, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1162 :
    b6tm_00abb_evBoxOk 6 ⟨3060, 3061, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1163 :
    b6tm_00abb_evBoxOk 6 ⟨3061, 3062, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1164 :
    b6tm_00abb_evBoxOk 6 ⟨3062, 3063, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1165 :
    b6tm_00abb_evBoxOk 6 ⟨3063, 3064, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1166 :
    b6tm_00abb_evBoxOk 6 ⟨3064, 3065, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1167 :
    b6tm_00abb_evBoxOk 6 ⟨3065, 3066, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1168 :
    b6tm_00abb_evBoxOk 6 ⟨3066, 3067, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1169 :
    b6tm_00abb_evBoxOk 6 ⟨3067, 3068, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1170 :
    b6tm_00abb_evBoxOk 6 ⟨3068, 3069, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1171 :
    b6tm_00abb_evBoxOk 6 ⟨3069, 3070, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1172 :
    b6tm_00abb_evBoxOk 6 ⟨3070, 3071, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1173 :
    b6tm_00abb_evBoxOk 6 ⟨3071, 3072, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1174 :
    b6tm_00abb_evBoxOk 6 ⟨3072, 3073, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1175 :
    b6tm_00abb_evBoxOk 6 ⟨3073, 3074, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1176 :
    b6tm_00abb_evBoxOk 6 ⟨3074, 3075, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1177 :
    b6tm_00abb_evBoxOk 6 ⟨3075, 3076, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1178 :
    b6tm_00abb_evBoxOk 6 ⟨3076, 3077, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1179 :
    b6tm_00abb_evBoxOk 6 ⟨3077, 3078, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1180 :
    b6tm_00abb_evBoxOk 6 ⟨3078, 3079, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1181 :
    b6tm_00abb_evBoxOk 6 ⟨3079, 3080, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1182 :
    b6tm_00abb_evBoxOk 6 ⟨3080, 3081, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1183 :
    b6tm_00abb_evBoxOk 6 ⟨3081, 3082, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1184 :
    b6tm_00abb_evBoxOk 6 ⟨3082, 3083, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1185 :
    b6tm_00abb_evBoxOk 6 ⟨3083, 3084, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1186 :
    b6tm_00abb_evBoxOk 6 ⟨3084, 3085, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1187 :
    b6tm_00abb_evBoxOk 6 ⟨3085, 3086, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1188 :
    b6tm_00abb_evBoxOk 6 ⟨3086, 3087, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1189 :
    b6tm_00abb_evBoxOk 6 ⟨3087, 3088, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1190 :
    b6tm_00abb_evBoxOk 6 ⟨3088, 3089, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1191 :
    b6tm_00abb_evBoxOk 6 ⟨3089, 3090, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1192 :
    b6tm_00abb_evBoxOk 6 ⟨3090, 3091, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1193 :
    b6tm_00abb_evBoxOk 6 ⟨3091, 3092, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1194 :
    b6tm_00abb_evBoxOk 6 ⟨3092, 3093, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1195 :
    b6tm_00abb_evBoxOk 6 ⟨3093, 3094, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1196 :
    b6tm_00abb_evBoxOk 6 ⟨3094, 3095, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1197 :
    b6tm_00abb_evBoxOk 6 ⟨3095, 3096, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1198 :
    b6tm_00abb_evBoxOk 6 ⟨3096, 3097, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1199 :
    b6tm_00abb_evBoxOk 6 ⟨3097, 3098, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1200 :
    b6tm_00abb_evBoxOk 6 ⟨3098, 3099, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1201 :
    b6tm_00abb_evBoxOk 6 ⟨3099, 3100, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1202 :
    b6tm_00abb_evBoxOk 6 ⟨3100, 3101, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1203 :
    b6tm_00abb_evBoxOk 6 ⟨3101, 3102, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1204 :
    b6tm_00abb_evBoxOk 6 ⟨3102, 3103, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1205 :
    b6tm_00abb_evBoxOk 6 ⟨3103, 3104, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1206 :
    b6tm_00abb_evBoxOk 6 ⟨3104, 3105, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1207 :
    b6tm_00abb_evBoxOk 6 ⟨3105, 3106, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1208 :
    b6tm_00abb_evBoxOk 6 ⟨3106, 3107, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1209 :
    b6tm_00abb_evBoxOk 6 ⟨3107, 3108, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1210 :
    b6tm_00abb_evBoxOk 6 ⟨3108, 3109, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1211 :
    b6tm_00abb_evBoxOk 6 ⟨3109, 3110, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1212 :
    b6tm_00abb_evBoxOk 6 ⟨3110, 3111, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1213 :
    b6tm_00abb_evBoxOk 6 ⟨3111, 3112, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1214 :
    b6tm_00abb_evBoxOk 6 ⟨3112, 3113, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1215 :
    b6tm_00abb_evBoxOk 6 ⟨3113, 3114, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1216 :
    b6tm_00abb_evBoxOk 6 ⟨3114, 3115, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1217 :
    b6tm_00abb_evBoxOk 6 ⟨3115, 3116, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1218 :
    b6tm_00abb_evBoxOk 6 ⟨3116, 3117, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1219 :
    b6tm_00abb_evBoxOk 6 ⟨3117, 3118, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1220 :
    b6tm_00abb_evBoxOk 6 ⟨3118, 3119, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1221 :
    b6tm_00abb_evBoxOk 6 ⟨3119, 3120, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1222 :
    b6tm_00abb_evBoxOk 6 ⟨3120, 3121, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1223 :
    b6tm_00abb_evBoxOk 6 ⟨3121, 3122, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1224 :
    b6tm_00abb_evBoxOk 6 ⟨3122, 3123, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1225 :
    b6tm_00abb_evBoxOk 6 ⟨3123, 3124, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1226 :
    b6tm_00abb_evBoxOk 6 ⟨3124, 3125, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1227 :
    b6tm_00abb_evBoxOk 6 ⟨3125, 3126, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1228 :
    b6tm_00abb_evBoxOk 6 ⟨3126, 3127, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1229 :
    b6tm_00abb_evBoxOk 6 ⟨3127, 3128, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1230 :
    b6tm_00abb_evBoxOk 6 ⟨3128, 3129, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1231 :
    b6tm_00abb_evBoxOk 6 ⟨3129, 3130, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1232 :
    b6tm_00abb_evBoxOk 6 ⟨3130, 3131, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1233 :
    b6tm_00abb_evBoxOk 6 ⟨3131, 3132, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1234 :
    b6tm_00abb_evBoxOk 6 ⟨3132, 3133, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1235 :
    b6tm_00abb_evBoxOk 6 ⟨3133, 3134, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1236 :
    b6tm_00abb_evBoxOk 6 ⟨3134, 3135, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1237 :
    b6tm_00abb_evBoxOk 6 ⟨3135, 3136, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1238 :
    b6tm_00abb_evBoxOk 6 ⟨3136, 3137, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1239 :
    b6tm_00abb_evBoxOk 6 ⟨3137, 3138, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1240 :
    b6tm_00abb_evBoxOk 6 ⟨3138, 3139, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1241 :
    b6tm_00abb_evBoxOk 6 ⟨3139, 3140, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1242 :
    b6tm_00abb_evBoxOk 6 ⟨3140, 3141, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1243 :
    b6tm_00abb_evBoxOk 6 ⟨3141, 3142, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1244 :
    b6tm_00abb_evBoxOk 6 ⟨3142, 3143, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1245 :
    b6tm_00abb_evBoxOk 6 ⟨3143, 3144, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1246 :
    b6tm_00abb_evBoxOk 6 ⟨3144, 3145, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1247 :
    b6tm_00abb_evBoxOk 6 ⟨3145, 3146, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1248 :
    b6tm_00abb_evBoxOk 6 ⟨3146, 3147, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1249 :
    b6tm_00abb_evBoxOk 6 ⟨3147, 3148, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1250 :
    b6tm_00abb_evBoxOk 6 ⟨3148, 3149, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1251 :
    b6tm_00abb_evBoxOk 6 ⟨3149, 3150, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1252 :
    b6tm_00abb_evBoxOk 6 ⟨3150, 3151, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1253 :
    b6tm_00abb_evBoxOk 6 ⟨3151, 3152, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1254 :
    b6tm_00abb_evBoxOk 6 ⟨3152, 3153, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1255 :
    b6tm_00abb_evBoxOk 6 ⟨3153, 3154, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1256 :
    b6tm_00abb_evBoxOk 6 ⟨3154, 3155, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1257 :
    b6tm_00abb_evBoxOk 6 ⟨3155, 3156, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1258 :
    b6tm_00abb_evBoxOk 6 ⟨3156, 3157, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1259 :
    b6tm_00abb_evBoxOk 6 ⟨3157, 3158, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1260 :
    b6tm_00abb_evBoxOk 6 ⟨3158, 3159, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1261 :
    b6tm_00abb_evBoxOk 6 ⟨3159, 3160, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1262 :
    b6tm_00abb_evBoxOk 6 ⟨3160, 3161, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1263 :
    b6tm_00abb_evBoxOk 6 ⟨3161, 3162, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1264 :
    b6tm_00abb_evBoxOk 6 ⟨3162, 3163, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1265 :
    b6tm_00abb_evBoxOk 6 ⟨3163, 3164, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1266 :
    b6tm_00abb_evBoxOk 6 ⟨3164, 3165, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1267 :
    b6tm_00abb_evBoxOk 6 ⟨3165, 3166, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1268 :
    b6tm_00abb_evBoxOk 6 ⟨3166, 3167, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1269 :
    b6tm_00abb_evBoxOk 6 ⟨3167, 3168, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1270 :
    b6tm_00abb_evBoxOk 6 ⟨3168, 3169, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1271 :
    b6tm_00abb_evBoxOk 6 ⟨3169, 3170, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1272 :
    b6tm_00abb_evBoxOk 6 ⟨3170, 3171, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1273 :
    b6tm_00abb_evBoxOk 6 ⟨3171, 3172, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1274 :
    b6tm_00abb_evBoxOk 6 ⟨3172, 3173, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1275 :
    b6tm_00abb_evBoxOk 6 ⟨3173, 3174, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1276 :
    b6tm_00abb_evBoxOk 6 ⟨3174, 3175, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1277 :
    b6tm_00abb_evBoxOk 6 ⟨3175, 3176, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1278 :
    b6tm_00abb_evBoxOk 6 ⟨3176, 3177, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1279 :
    b6tm_00abb_evBoxOk 6 ⟨3177, 3178, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1280 :
    b6tm_00abb_evBoxOk 6 ⟨3178, 3179, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1281 :
    b6tm_00abb_evBoxOk 6 ⟨3179, 3180, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1282 :
    b6tm_00abb_evBoxOk 6 ⟨3180, 3181, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1283 :
    b6tm_00abb_evBoxOk 6 ⟨3181, 3182, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1284 :
    b6tm_00abb_evBoxOk 6 ⟨3182, 3183, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1285 :
    b6tm_00abb_evBoxOk 6 ⟨3183, 3184, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1286 :
    b6tm_00abb_evBoxOk 6 ⟨3184, 3185, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1287 :
    b6tm_00abb_evBoxOk 6 ⟨3185, 3186, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1288 :
    b6tm_00abb_evBoxOk 6 ⟨3186, 3187, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1289 :
    b6tm_00abb_evBoxOk 6 ⟨3187, 3188, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1290 :
    b6tm_00abb_evBoxOk 6 ⟨3188, 3189, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1291 :
    b6tm_00abb_evBoxOk 6 ⟨3189, 3190, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1292 :
    b6tm_00abb_evBoxOk 6 ⟨3190, 3191, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1293 :
    b6tm_00abb_evBoxOk 6 ⟨3191, 3192, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1294 :
    b6tm_00abb_evBoxOk 6 ⟨3192, 3193, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1295 :
    b6tm_00abb_evBoxOk 6 ⟨3193, 3194, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1296 :
    b6tm_00abb_evBoxOk 6 ⟨3194, 3195, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1297 :
    b6tm_00abb_evBoxOk 6 ⟨3195, 3196, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1298 :
    b6tm_00abb_evBoxOk 6 ⟨3196, 3197, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1299 :
    b6tm_00abb_evBoxOk 6 ⟨3197, 3198, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1300 :
    b6tm_00abb_evBoxOk 6 ⟨3198, 3199, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1301 :
    b6tm_00abb_evBoxOk 6 ⟨3199, 3200, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1302 :
    b6tm_00abb_evBoxOk 6 ⟨3200, 3201, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1303 :
    b6tm_00abb_evBoxOk 6 ⟨3201, 3202, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1304 :
    b6tm_00abb_evBoxOk 6 ⟨3202, 3203, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1305 :
    b6tm_00abb_evBoxOk 6 ⟨3203, 3204, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1306 :
    b6tm_00abb_evBoxOk 6 ⟨3204, 3205, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1307 :
    b6tm_00abb_evBoxOk 6 ⟨3205, 3206, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1308 :
    b6tm_00abb_evBoxOk 6 ⟨3206, 3207, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1309 :
    b6tm_00abb_evBoxOk 6 ⟨3207, 3208, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1310 :
    b6tm_00abb_evBoxOk 6 ⟨3208, 3209, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1311 :
    b6tm_00abb_evBoxOk 6 ⟨3209, 3210, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1312 :
    b6tm_00abb_evBoxOk 6 ⟨3210, 3211, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1313 :
    b6tm_00abb_evBoxOk 6 ⟨3211, 3212, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1314 :
    b6tm_00abb_evBoxOk 6 ⟨3212, 3213, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1315 :
    b6tm_00abb_evBoxOk 6 ⟨3213, 3214, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1316 :
    b6tm_00abb_evBoxOk 6 ⟨3214, 3215, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1317 :
    b6tm_00abb_evBoxOk 6 ⟨3215, 3216, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1318 :
    b6tm_00abb_evBoxOk 6 ⟨3216, 3217, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1319 :
    b6tm_00abb_evBoxOk 6 ⟨3217, 3218, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1320 :
    b6tm_00abb_evBoxOk 6 ⟨3218, 3219, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1321 :
    b6tm_00abb_evBoxOk 6 ⟨3219, 3220, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1322 :
    b6tm_00abb_evBoxOk 6 ⟨3220, 3221, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1323 :
    b6tm_00abb_evBoxOk 6 ⟨3221, 3222, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1324 :
    b6tm_00abb_evBoxOk 6 ⟨3222, 3223, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1325 :
    b6tm_00abb_evBoxOk 6 ⟨3223, 3224, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1326 :
    b6tm_00abb_evBoxOk 6 ⟨3224, 3225, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1327 :
    b6tm_00abb_evBoxOk 6 ⟨3225, 3226, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1328 :
    b6tm_00abb_evBoxOk 6 ⟨3226, 3227, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1329 :
    b6tm_00abb_evBoxOk 6 ⟨3227, 3228, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1330 :
    b6tm_00abb_evBoxOk 6 ⟨3228, 3229, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1331 :
    b6tm_00abb_evBoxOk 6 ⟨3229, 3230, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1332 :
    b6tm_00abb_evBoxOk 6 ⟨3230, 3231, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1333 :
    b6tm_00abb_evBoxOk 6 ⟨3231, 3232, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1334 :
    b6tm_00abb_evBoxOk 6 ⟨3232, 3233, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1335 :
    b6tm_00abb_evBoxOk 6 ⟨3233, 3234, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1336 :
    b6tm_00abb_evBoxOk 6 ⟨3234, 3235, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1337 :
    b6tm_00abb_evBoxOk 6 ⟨3235, 3236, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1338 :
    b6tm_00abb_evBoxOk 6 ⟨3236, 3237, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1339 :
    b6tm_00abb_evBoxOk 6 ⟨3237, 3238, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1340 :
    b6tm_00abb_evBoxOk 6 ⟨3238, 3239, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1341 :
    b6tm_00abb_evBoxOk 6 ⟨3239, 3240, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1342 :
    b6tm_00abb_evBoxOk 6 ⟨3240, 3241, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1343 :
    b6tm_00abb_evBoxOk 6 ⟨3241, 3242, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1344 :
    b6tm_00abb_evBoxOk 6 ⟨3242, 3243, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1345 :
    b6tm_00abb_evBoxOk 6 ⟨3243, 3244, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1346 :
    b6tm_00abb_evBoxOk 6 ⟨3244, 3245, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1347 :
    b6tm_00abb_evBoxOk 6 ⟨3245, 3246, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1348 :
    b6tm_00abb_evBoxOk 6 ⟨3246, 3247, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1349 :
    b6tm_00abb_evBoxOk 6 ⟨3247, 3248, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1350 :
    b6tm_00abb_evBoxOk 6 ⟨3248, 3249, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1351 :
    b6tm_00abb_evBoxOk 6 ⟨3249, 3250, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1352 :
    b6tm_00abb_evBoxOk 6 ⟨3250, 3251, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1353 :
    b6tm_00abb_evBoxOk 6 ⟨3251, 3252, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1354 :
    b6tm_00abb_evBoxOk 6 ⟨3252, 3253, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1355 :
    b6tm_00abb_evBoxOk 6 ⟨3253, 3254, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1356 :
    b6tm_00abb_evBoxOk 6 ⟨3254, 3255, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1357 :
    b6tm_00abb_evBoxOk 6 ⟨3255, 3256, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1358 :
    b6tm_00abb_evBoxOk 6 ⟨3256, 3257, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1359 :
    b6tm_00abb_evBoxOk 6 ⟨3257, 3258, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1360 :
    b6tm_00abb_evBoxOk 6 ⟨3258, 3259, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1361 :
    b6tm_00abb_evBoxOk 6 ⟨3259, 3260, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1362 :
    b6tm_00abb_evBoxOk 6 ⟨3260, 3261, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1363 :
    b6tm_00abb_evBoxOk 6 ⟨3261, 3262, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1364 :
    b6tm_00abb_evBoxOk 6 ⟨3262, 3263, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1365 :
    b6tm_00abb_evBoxOk 6 ⟨3263, 3264, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1366 :
    b6tm_00abb_evBoxOk 6 ⟨3264, 3265, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1367 :
    b6tm_00abb_evBoxOk 6 ⟨3265, 3266, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1368 :
    b6tm_00abb_evBoxOk 6 ⟨3266, 3267, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1369 :
    b6tm_00abb_evBoxOk 6 ⟨3267, 3268, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1370 :
    b6tm_00abb_evBoxOk 6 ⟨3268, 3269, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1371 :
    b6tm_00abb_evBoxOk 6 ⟨3269, 3270, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1372 :
    b6tm_00abb_evBoxOk 6 ⟨3270, 3271, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1373 :
    b6tm_00abb_evBoxOk 6 ⟨3271, 3272, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1374 :
    b6tm_00abb_evBoxOk 6 ⟨3272, 3273, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1375 :
    b6tm_00abb_evBoxOk 6 ⟨3273, 3274, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1376 :
    b6tm_00abb_evBoxOk 6 ⟨3274, 3275, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1377 :
    b6tm_00abb_evBoxOk 6 ⟨3275, 3276, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1378 :
    b6tm_00abb_evBoxOk 6 ⟨3276, 3277, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1379 :
    b6tm_00abb_evBoxOk 6 ⟨3277, 3278, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1380 :
    b6tm_00abb_evBoxOk 6 ⟨3278, 3279, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1381 :
    b6tm_00abb_evBoxOk 6 ⟨3279, 3280, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1382 :
    b6tm_00abb_evBoxOk 6 ⟨3280, 3281, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1383 :
    b6tm_00abb_evBoxOk 6 ⟨3281, 3282, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1384 :
    b6tm_00abb_evBoxOk 6 ⟨3282, 3283, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1385 :
    b6tm_00abb_evBoxOk 6 ⟨3283, 3284, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1386 :
    b6tm_00abb_evBoxOk 6 ⟨3284, 3285, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1387 :
    b6tm_00abb_evBoxOk 6 ⟨3285, 3286, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1388 :
    b6tm_00abb_evBoxOk 6 ⟨3286, 3287, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1389 :
    b6tm_00abb_evBoxOk 6 ⟨3287, 3288, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1390 :
    b6tm_00abb_evBoxOk 6 ⟨3288, 3289, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1391 :
    b6tm_00abb_evBoxOk 6 ⟨3289, 3290, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1392 :
    b6tm_00abb_evBoxOk 6 ⟨3290, 3291, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1393 :
    b6tm_00abb_evBoxOk 6 ⟨3291, 3292, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1394 :
    b6tm_00abb_evBoxOk 6 ⟨3292, 3293, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1395 :
    b6tm_00abb_evBoxOk 6 ⟨3293, 3294, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1396 :
    b6tm_00abb_evBoxOk 6 ⟨3294, 3295, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1397 :
    b6tm_00abb_evBoxOk 6 ⟨3295, 3296, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1398 :
    b6tm_00abb_evBoxOk 6 ⟨3296, 3297, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1399 :
    b6tm_00abb_evBoxOk 6 ⟨3297, 3298, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1400 :
    b6tm_00abb_evBoxOk 6 ⟨3298, 3299, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1401 :
    b6tm_00abb_evBoxOk 6 ⟨3299, 3300, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1402 :
    b6tm_00abb_evBoxOk 6 ⟨3300, 3301, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1403 :
    b6tm_00abb_evBoxOk 6 ⟨3301, 3302, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1404 :
    b6tm_00abb_evBoxOk 6 ⟨3302, 3303, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1405 :
    b6tm_00abb_evBoxOk 6 ⟨3303, 3304, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1406 :
    b6tm_00abb_evBoxOk 6 ⟨3304, 3305, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1407 :
    b6tm_00abb_evBoxOk 6 ⟨3305, 3306, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1408 :
    b6tm_00abb_evBoxOk 6 ⟨3306, 3307, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1409 :
    b6tm_00abb_evBoxOk 6 ⟨3307, 3308, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1410 :
    b6tm_00abb_evBoxOk 6 ⟨3308, 3309, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1411 :
    b6tm_00abb_evBoxOk 6 ⟨3309, 3310, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1412 :
    b6tm_00abb_evBoxOk 6 ⟨3310, 3311, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1413 :
    b6tm_00abb_evBoxOk 6 ⟨3311, 3312, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1414 :
    b6tm_00abb_evBoxOk 6 ⟨3312, 3313, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1415 :
    b6tm_00abb_evBoxOk 6 ⟨3313, 3314, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1416 :
    b6tm_00abb_evBoxOk 6 ⟨3314, 3315, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1417 :
    b6tm_00abb_evBoxOk 6 ⟨3315, 3316, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1418 :
    b6tm_00abb_evBoxOk 6 ⟨3316, 3317, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1419 :
    b6tm_00abb_evBoxOk 6 ⟨3317, 3318, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1420 :
    b6tm_00abb_evBoxOk 6 ⟨3318, 3319, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1421 :
    b6tm_00abb_evBoxOk 6 ⟨3319, 3320, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1422 :
    b6tm_00abb_evBoxOk 6 ⟨3320, 3321, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1423 :
    b6tm_00abb_evBoxOk 6 ⟨3321, 3322, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1424 :
    b6tm_00abb_evBoxOk 6 ⟨3322, 3323, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1425 :
    b6tm_00abb_evBoxOk 6 ⟨3323, 3324, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1426 :
    b6tm_00abb_evBoxOk 6 ⟨3324, 3325, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1427 :
    b6tm_00abb_evBoxOk 6 ⟨3325, 3326, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1428 :
    b6tm_00abb_evBoxOk 6 ⟨3326, 3327, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1429 :
    b6tm_00abb_evBoxOk 6 ⟨3327, 3328, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1430 :
    b6tm_00abb_evBoxOk 6 ⟨3328, 3329, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1431 :
    b6tm_00abb_evBoxOk 6 ⟨3329, 3330, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1432 :
    b6tm_00abb_evBoxOk 6 ⟨3330, 3331, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1433 :
    b6tm_00abb_evBoxOk 6 ⟨3331, 3332, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1434 :
    b6tm_00abb_evBoxOk 6 ⟨3332, 3333, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1435 :
    b6tm_00abb_evBoxOk 6 ⟨3333, 3334, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1436 :
    b6tm_00abb_evBoxOk 6 ⟨3334, 3335, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1437 :
    b6tm_00abb_evBoxOk 6 ⟨3335, 3336, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1438 :
    b6tm_00abb_evBoxOk 6 ⟨3336, 3337, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1439 :
    b6tm_00abb_evBoxOk 6 ⟨3337, 3338, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1440 :
    b6tm_00abb_evBoxOk 6 ⟨3338, 3339, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1441 :
    b6tm_00abb_evBoxOk 6 ⟨3339, 3340, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1442 :
    b6tm_00abb_evBoxOk 6 ⟨3340, 3341, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1443 :
    b6tm_00abb_evBoxOk 6 ⟨3341, 3342, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1444 :
    b6tm_00abb_evBoxOk 6 ⟨3342, 3343, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1445 :
    b6tm_00abb_evBoxOk 6 ⟨3343, 3344, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1446 :
    b6tm_00abb_evBoxOk 6 ⟨3344, 3345, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1447 :
    b6tm_00abb_evBoxOk 6 ⟨3345, 3346, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1448 :
    b6tm_00abb_evBoxOk 6 ⟨3346, 3347, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1449 :
    b6tm_00abb_evBoxOk 6 ⟨3347, 3348, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1450 :
    b6tm_00abb_evBoxOk 6 ⟨3348, 3349, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1451 :
    b6tm_00abb_evBoxOk 6 ⟨3349, 3350, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1452 :
    b6tm_00abb_evBoxOk 6 ⟨3350, 3351, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1453 :
    b6tm_00abb_evBoxOk 6 ⟨3351, 3352, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1454 :
    b6tm_00abb_evBoxOk 6 ⟨3352, 3353, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1455 :
    b6tm_00abb_evBoxOk 6 ⟨3353, 3354, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1456 :
    b6tm_00abb_evBoxOk 6 ⟨3354, 3355, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1457 :
    b6tm_00abb_evBoxOk 6 ⟨3355, 3357, 256, 24, 9, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1458 :
    b6tm_00abb_evBoxOk 6 ⟨3357, 3359, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1459 :
    b6tm_00abb_evBoxOk 6 ⟨3359, 3361, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1460 :
    b6tm_00abb_evBoxOk 6 ⟨3361, 3363, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1461 :
    b6tm_00abb_evBoxOk 6 ⟨3363, 3365, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1462 :
    b6tm_00abb_evBoxOk 6 ⟨3365, 3367, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1463 :
    b6tm_00abb_evBoxOk 6 ⟨3367, 3369, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1464 :
    b6tm_00abb_evBoxOk 6 ⟨3369, 3371, 256, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1465 :
    b6tm_00abb_evBoxOk 6 ⟨3371, 3373, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1466 :
    b6tm_00abb_evBoxOk 6 ⟨3373, 3375, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1467 :
    b6tm_00abb_evBoxOk 6 ⟨3375, 3377, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1468 :
    b6tm_00abb_evBoxOk 6 ⟨3377, 3379, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1469 :
    b6tm_00abb_evBoxOk 6 ⟨3379, 3381, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1470 :
    b6tm_00abb_evBoxOk 6 ⟨3381, 3383, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1471 :
    b6tm_00abb_evBoxOk 6 ⟨3383, 3385, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1472 :
    b6tm_00abb_evBoxOk 6 ⟨3385, 3387, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1473 :
    b6tm_00abb_evBoxOk 6 ⟨3387, 3389, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1474 :
    b6tm_00abb_evBoxOk 6 ⟨3389, 3391, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1475 :
    b6tm_00abb_evBoxOk 6 ⟨3391, 3393, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1476 :
    b6tm_00abb_evBoxOk 6 ⟨3393, 3395, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1477 :
    b6tm_00abb_evBoxOk 6 ⟨3395, 3397, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1478 :
    b6tm_00abb_evBoxOk 6 ⟨3397, 3399, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1479 :
    b6tm_00abb_evBoxOk 6 ⟨3399, 3401, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1480 :
    b6tm_00abb_evBoxOk 6 ⟨3401, 3403, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1481 :
    b6tm_00abb_evBoxOk 6 ⟨3403, 3405, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1482 :
    b6tm_00abb_evBoxOk 6 ⟨3405, 3407, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1483 :
    b6tm_00abb_evBoxOk 6 ⟨3407, 3409, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1484 :
    b6tm_00abb_evBoxOk 6 ⟨3409, 3411, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1485 :
    b6tm_00abb_evBoxOk 6 ⟨3411, 3413, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1486 :
    b6tm_00abb_evBoxOk 6 ⟨3413, 3415, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1487 :
    b6tm_00abb_evBoxOk 6 ⟨3415, 3417, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1488 :
    b6tm_00abb_evBoxOk 6 ⟨3417, 3419, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1489 :
    b6tm_00abb_evBoxOk 6 ⟨3419, 3421, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1490 :
    b6tm_00abb_evBoxOk 6 ⟨3421, 3423, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1491 :
    b6tm_00abb_evBoxOk 6 ⟨3423, 3425, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1492 :
    b6tm_00abb_evBoxOk 6 ⟨3425, 3427, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1493 :
    b6tm_00abb_evBoxOk 6 ⟨3427, 3429, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1494 :
    b6tm_00abb_evBoxOk 6 ⟨3429, 3431, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1495 :
    b6tm_00abb_evBoxOk 6 ⟨3431, 3433, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1496 :
    b6tm_00abb_evBoxOk 6 ⟨3433, 3435, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1497 :
    b6tm_00abb_evBoxOk 6 ⟨3435, 3437, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1498 :
    b6tm_00abb_evBoxOk 6 ⟨3437, 3439, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1499 :
    b6tm_00abb_evBoxOk 6 ⟨3439, 3441, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1500 :
    b6tm_00abb_evBoxOk 6 ⟨3441, 3443, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1501 :
    b6tm_00abb_evBoxOk 6 ⟨3443, 3445, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1502 :
    b6tm_00abb_evBoxOk 6 ⟨3445, 3447, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1503 :
    b6tm_00abb_evBoxOk 6 ⟨3447, 3449, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1504 :
    b6tm_00abb_evBoxOk 6 ⟨3449, 3451, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1505 :
    b6tm_00abb_evBoxOk 6 ⟨3451, 3453, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1506 :
    b6tm_00abb_evBoxOk 6 ⟨3453, 3455, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1507 :
    b6tm_00abb_evBoxOk 6 ⟨3455, 3457, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1508 :
    b6tm_00abb_evBoxOk 6 ⟨3457, 3459, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1509 :
    b6tm_00abb_evBoxOk 6 ⟨3459, 3461, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1510 :
    b6tm_00abb_evBoxOk 6 ⟨3461, 3463, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1511 :
    b6tm_00abb_evBoxOk 6 ⟨3463, 3465, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1512 :
    b6tm_00abb_evBoxOk 6 ⟨3465, 3467, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1513 :
    b6tm_00abb_evBoxOk 6 ⟨3467, 3469, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1514 :
    b6tm_00abb_evBoxOk 6 ⟨3469, 3471, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1515 :
    b6tm_00abb_evBoxOk 6 ⟨3471, 3473, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1516 :
    b6tm_00abb_evBoxOk 6 ⟨3473, 3475, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1517 :
    b6tm_00abb_evBoxOk 6 ⟨3475, 3477, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1518 :
    b6tm_00abb_evBoxOk 6 ⟨3477, 3479, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1519 :
    b6tm_00abb_evBoxOk 6 ⟨3479, 3481, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1520 :
    b6tm_00abb_evBoxOk 6 ⟨3481, 3483, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1521 :
    b6tm_00abb_evBoxOk 6 ⟨3483, 3485, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1522 :
    b6tm_00abb_evBoxOk 6 ⟨3485, 3487, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1523 :
    b6tm_00abb_evBoxOk 6 ⟨3487, 3489, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1524 :
    b6tm_00abb_evBoxOk 6 ⟨3489, 3491, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1525 :
    b6tm_00abb_evBoxOk 6 ⟨3491, 3493, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1526 :
    b6tm_00abb_evBoxOk 6 ⟨3493, 3495, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1527 :
    b6tm_00abb_evBoxOk 6 ⟨3495, 3497, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1528 :
    b6tm_00abb_evBoxOk 6 ⟨3497, 3499, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1529 :
    b6tm_00abb_evBoxOk 6 ⟨3499, 3501, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1530 :
    b6tm_00abb_evBoxOk 6 ⟨3501, 3503, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1531 :
    b6tm_00abb_evBoxOk 6 ⟨3503, 3505, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1532 :
    b6tm_00abb_evBoxOk 6 ⟨3505, 3507, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1533 :
    b6tm_00abb_evBoxOk 6 ⟨3507, 3509, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1534 :
    b6tm_00abb_evBoxOk 6 ⟨3509, 3511, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1535 :
    b6tm_00abb_evBoxOk 6 ⟨3511, 3513, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1536 :
    b6tm_00abb_evBoxOk 6 ⟨3513, 3515, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1537 :
    b6tm_00abb_evBoxOk 6 ⟨3515, 3517, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1538 :
    b6tm_00abb_evBoxOk 6 ⟨3517, 3519, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1539 :
    b6tm_00abb_evBoxOk 6 ⟨3519, 3521, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1540 :
    b6tm_00abb_evBoxOk 6 ⟨3521, 3523, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1541 :
    b6tm_00abb_evBoxOk 6 ⟨3523, 3525, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1542 :
    b6tm_00abb_evBoxOk 6 ⟨3525, 3527, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1543 :
    b6tm_00abb_evBoxOk 6 ⟨3527, 3529, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1544 :
    b6tm_00abb_evBoxOk 6 ⟨3529, 3531, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1545 :
    b6tm_00abb_evBoxOk 6 ⟨3531, 3533, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1546 :
    b6tm_00abb_evBoxOk 6 ⟨3533, 3535, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1547 :
    b6tm_00abb_evBoxOk 6 ⟨3535, 3537, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1548 :
    b6tm_00abb_evBoxOk 6 ⟨3537, 3539, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1549 :
    b6tm_00abb_evBoxOk 6 ⟨3539, 3541, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1550 :
    b6tm_00abb_evBoxOk 6 ⟨3541, 3543, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1551 :
    b6tm_00abb_evBoxOk 6 ⟨3543, 3545, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1552 :
    b6tm_00abb_evBoxOk 6 ⟨3545, 3547, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1553 :
    b6tm_00abb_evBoxOk 6 ⟨3547, 3549, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1554 :
    b6tm_00abb_evBoxOk 6 ⟨3549, 3551, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1555 :
    b6tm_00abb_evBoxOk 6 ⟨3551, 3553, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1556 :
    b6tm_00abb_evBoxOk 6 ⟨3553, 3555, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1557 :
    b6tm_00abb_evBoxOk 6 ⟨3555, 3557, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1558 :
    b6tm_00abb_evBoxOk 6 ⟨3557, 3559, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1559 :
    b6tm_00abb_evBoxOk 6 ⟨3559, 3561, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1560 :
    b6tm_00abb_evBoxOk 6 ⟨3561, 3563, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1561 :
    b6tm_00abb_evBoxOk 6 ⟨3563, 3565, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1562 :
    b6tm_00abb_evBoxOk 6 ⟨3565, 3567, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1563 :
    b6tm_00abb_evBoxOk 6 ⟨3567, 3569, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1564 :
    b6tm_00abb_evBoxOk 6 ⟨3569, 3571, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1565 :
    b6tm_00abb_evBoxOk 6 ⟨3571, 3573, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1566 :
    b6tm_00abb_evBoxOk 6 ⟨3573, 3575, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1567 :
    b6tm_00abb_evBoxOk 6 ⟨3575, 3577, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1568 :
    b6tm_00abb_evBoxOk 6 ⟨3577, 3579, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1569 :
    b6tm_00abb_evBoxOk 6 ⟨3579, 3581, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1570 :
    b6tm_00abb_evBoxOk 6 ⟨3581, 3583, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1571 :
    b6tm_00abb_evBoxOk 6 ⟨3583, 3585, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1572 :
    b6tm_00abb_evBoxOk 6 ⟨3585, 3587, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1573 :
    b6tm_00abb_evBoxOk 6 ⟨3587, 3589, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1574 :
    b6tm_00abb_evBoxOk 6 ⟨3589, 3591, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1575 :
    b6tm_00abb_evBoxOk 6 ⟨3591, 3593, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1576 :
    b6tm_00abb_evBoxOk 6 ⟨3593, 3595, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1577 :
    b6tm_00abb_evBoxOk 6 ⟨3595, 3597, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1578 :
    b6tm_00abb_evBoxOk 6 ⟨3597, 3599, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1579 :
    b6tm_00abb_evBoxOk 6 ⟨3599, 3601, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1580 :
    b6tm_00abb_evBoxOk 6 ⟨3601, 3603, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1581 :
    b6tm_00abb_evBoxOk 6 ⟨3603, 3605, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1582 :
    b6tm_00abb_evBoxOk 6 ⟨3605, 3607, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1583 :
    b6tm_00abb_evBoxOk 6 ⟨3607, 3609, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1584 :
    b6tm_00abb_evBoxOk 6 ⟨3609, 3611, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1585 :
    b6tm_00abb_evBoxOk 6 ⟨3611, 3613, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1586 :
    b6tm_00abb_evBoxOk 6 ⟨3613, 3615, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1587 :
    b6tm_00abb_evBoxOk 6 ⟨3615, 3617, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1588 :
    b6tm_00abb_evBoxOk 6 ⟨3617, 3619, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1589 :
    b6tm_00abb_evBoxOk 6 ⟨3619, 3621, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1590 :
    b6tm_00abb_evBoxOk 6 ⟨3621, 3623, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1591 :
    b6tm_00abb_evBoxOk 6 ⟨3623, 3625, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1592 :
    b6tm_00abb_evBoxOk 6 ⟨3625, 3627, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1593 :
    b6tm_00abb_evBoxOk 6 ⟨3627, 3629, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1594 :
    b6tm_00abb_evBoxOk 6 ⟨3629, 3631, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1595 :
    b6tm_00abb_evBoxOk 6 ⟨3631, 3633, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1596 :
    b6tm_00abb_evBoxOk 6 ⟨3633, 3635, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1597 :
    b6tm_00abb_evBoxOk 6 ⟨3635, 3637, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1598 :
    b6tm_00abb_evBoxOk 6 ⟨3637, 3639, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1599 :
    b6tm_00abb_evBoxOk 6 ⟨3639, 3641, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1600 :
    b6tm_00abb_evBoxOk 6 ⟨3641, 3643, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1601 :
    b6tm_00abb_evBoxOk 6 ⟨3643, 3645, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1602 :
    b6tm_00abb_evBoxOk 6 ⟨3645, 3647, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1603 :
    b6tm_00abb_evBoxOk 6 ⟨3647, 3649, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1604 :
    b6tm_00abb_evBoxOk 6 ⟨3649, 3651, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1605 :
    b6tm_00abb_evBoxOk 6 ⟨3651, 3653, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1606 :
    b6tm_00abb_evBoxOk 6 ⟨3653, 3655, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1607 :
    b6tm_00abb_evBoxOk 6 ⟨3655, 3657, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1608 :
    b6tm_00abb_evBoxOk 6 ⟨3657, 3659, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1609 :
    b6tm_00abb_evBoxOk 6 ⟨3659, 3661, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1610 :
    b6tm_00abb_evBoxOk 6 ⟨3661, 3663, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1611 :
    b6tm_00abb_evBoxOk 6 ⟨3663, 3665, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1612 :
    b6tm_00abb_evBoxOk 6 ⟨3665, 3667, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1613 :
    b6tm_00abb_evBoxOk 6 ⟨3667, 3669, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1614 :
    b6tm_00abb_evBoxOk 6 ⟨3669, 3671, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1615 :
    b6tm_00abb_evBoxOk 6 ⟨3671, 3673, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1616 :
    b6tm_00abb_evBoxOk 6 ⟨3673, 3675, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1617 :
    b6tm_00abb_evBoxOk 6 ⟨3675, 3677, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1618 :
    b6tm_00abb_evBoxOk 6 ⟨3677, 3679, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1619 :
    b6tm_00abb_evBoxOk 6 ⟨3679, 3681, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1620 :
    b6tm_00abb_evBoxOk 6 ⟨3681, 3683, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1621 :
    b6tm_00abb_evBoxOk 6 ⟨3683, 3685, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1622 :
    b6tm_00abb_evBoxOk 6 ⟨3685, 3687, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1623 :
    b6tm_00abb_evBoxOk 6 ⟨3687, 3689, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1624 :
    b6tm_00abb_evBoxOk 6 ⟨3689, 3691, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1625 :
    b6tm_00abb_evBoxOk 6 ⟨3691, 3693, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1626 :
    b6tm_00abb_evBoxOk 6 ⟨3693, 3695, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1627 :
    b6tm_00abb_evBoxOk 6 ⟨3695, 3697, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1628 :
    b6tm_00abb_evBoxOk 6 ⟨3697, 3699, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1629 :
    b6tm_00abb_evBoxOk 6 ⟨3699, 3701, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1630 :
    b6tm_00abb_evBoxOk 6 ⟨3701, 3703, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1631 :
    b6tm_00abb_evBoxOk 6 ⟨3703, 3705, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1632 :
    b6tm_00abb_evBoxOk 6 ⟨3705, 3707, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1633 :
    b6tm_00abb_evBoxOk 6 ⟨3707, 3709, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1634 :
    b6tm_00abb_evBoxOk 6 ⟨3709, 3711, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1635 :
    b6tm_00abb_evBoxOk 6 ⟨3711, 3713, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1636 :
    b6tm_00abb_evBoxOk 6 ⟨3713, 3715, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1637 :
    b6tm_00abb_evBoxOk 6 ⟨3715, 3717, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1638 :
    b6tm_00abb_evBoxOk 6 ⟨3717, 3719, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1639 :
    b6tm_00abb_evBoxOk 6 ⟨3719, 3721, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1640 :
    b6tm_00abb_evBoxOk 6 ⟨3721, 3723, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1641 :
    b6tm_00abb_evBoxOk 6 ⟨3723, 3725, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1642 :
    b6tm_00abb_evBoxOk 6 ⟨3725, 3727, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1643 :
    b6tm_00abb_evBoxOk 6 ⟨3727, 3729, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1644 :
    b6tm_00abb_evBoxOk 6 ⟨3729, 3731, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1645 :
    b6tm_00abb_evBoxOk 6 ⟨3731, 3733, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1646 :
    b6tm_00abb_evBoxOk 6 ⟨3733, 3735, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1647 :
    b6tm_00abb_evBoxOk 6 ⟨3735, 3737, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1648 :
    b6tm_00abb_evBoxOk 6 ⟨3737, 3739, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1649 :
    b6tm_00abb_evBoxOk 6 ⟨3739, 3741, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1650 :
    b6tm_00abb_evBoxOk 6 ⟨3741, 3743, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1651 :
    b6tm_00abb_evBoxOk 6 ⟨3743, 3745, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1652 :
    b6tm_00abb_evBoxOk 6 ⟨3745, 3749, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1653 :
    b6tm_00abb_evBoxOk 6 ⟨3749, 3753, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1654 :
    b6tm_00abb_evBoxOk 6 ⟨3753, 3757, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1655 :
    b6tm_00abb_evBoxOk 6 ⟨3757, 3761, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1656 :
    b6tm_00abb_evBoxOk 6 ⟨3761, 3765, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1657 :
    b6tm_00abb_evBoxOk 6 ⟨3765, 3769, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1658 :
    b6tm_00abb_evBoxOk 6 ⟨3769, 3773, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1659 :
    b6tm_00abb_evBoxOk 6 ⟨3773, 3777, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1660 :
    b6tm_00abb_evBoxOk 6 ⟨3777, 3781, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1661 :
    b6tm_00abb_evBoxOk 6 ⟨3781, 3785, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1662 :
    b6tm_00abb_evBoxOk 6 ⟨3785, 3789, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1663 :
    b6tm_00abb_evBoxOk 6 ⟨3789, 3793, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1664 :
    b6tm_00abb_evBoxOk 6 ⟨3793, 3797, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1665 :
    b6tm_00abb_evBoxOk 6 ⟨3797, 3801, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1666 :
    b6tm_00abb_evBoxOk 6 ⟨3801, 3805, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1667 :
    b6tm_00abb_evBoxOk 6 ⟨3805, 3809, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1668 :
    b6tm_00abb_evBoxOk 6 ⟨3809, 3813, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1669 :
    b6tm_00abb_evBoxOk 6 ⟨3813, 3817, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1670 :
    b6tm_00abb_evBoxOk 6 ⟨3817, 3821, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1671 :
    b6tm_00abb_evBoxOk 6 ⟨3821, 3825, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1672 :
    b6tm_00abb_evBoxOk 6 ⟨3825, 3829, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1673 :
    b6tm_00abb_evBoxOk 6 ⟨3829, 3833, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1674 :
    b6tm_00abb_evBoxOk 6 ⟨3833, 3837, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1675 :
    b6tm_00abb_evBoxOk 6 ⟨3837, 3841, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1676 :
    b6tm_00abb_evBoxOk 6 ⟨3841, 3845, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1677 :
    b6tm_00abb_evBoxOk 6 ⟨3845, 3849, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1678 :
    b6tm_00abb_evBoxOk 6 ⟨3849, 3853, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1679 :
    b6tm_00abb_evBoxOk 6 ⟨3853, 3857, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1680 :
    b6tm_00abb_evBoxOk 6 ⟨3857, 3861, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1681 :
    b6tm_00abb_evBoxOk 6 ⟨3861, 3865, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1682 :
    b6tm_00abb_evBoxOk 6 ⟨3865, 3869, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1683 :
    b6tm_00abb_evBoxOk 6 ⟨3869, 3873, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1684 :
    b6tm_00abb_evBoxOk 6 ⟨3873, 3877, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1685 :
    b6tm_00abb_evBoxOk 6 ⟨3877, 3881, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1686 :
    b6tm_00abb_evBoxOk 6 ⟨3881, 3885, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1687 :
    b6tm_00abb_evBoxOk 6 ⟨3885, 3889, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1688 :
    b6tm_00abb_evBoxOk 6 ⟨3889, 3893, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1689 :
    b6tm_00abb_evBoxOk 6 ⟨3893, 3897, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1690 :
    b6tm_00abb_evBoxOk 6 ⟨3897, 3901, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1691 :
    b6tm_00abb_evBoxOk 6 ⟨3901, 3905, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1692 :
    b6tm_00abb_evBoxOk 6 ⟨3905, 3909, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1693 :
    b6tm_00abb_evBoxOk 6 ⟨3909, 3913, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1694 :
    b6tm_00abb_evBoxOk 6 ⟨3913, 3917, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1695 :
    b6tm_00abb_evBoxOk 6 ⟨3917, 3921, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1696 :
    b6tm_00abb_evBoxOk 6 ⟨3921, 3925, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1697 :
    b6tm_00abb_evBoxOk 6 ⟨3925, 3929, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1698 :
    b6tm_00abb_evBoxOk 6 ⟨3929, 3933, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1699 :
    b6tm_00abb_evBoxOk 6 ⟨3933, 3937, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1700 :
    b6tm_00abb_evBoxOk 6 ⟨3937, 3941, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1701 :
    b6tm_00abb_evBoxOk 6 ⟨3941, 3945, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1702 :
    b6tm_00abb_evBoxOk 6 ⟨3945, 3949, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1703 :
    b6tm_00abb_evBoxOk 6 ⟨3949, 3953, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1704 :
    b6tm_00abb_evBoxOk 6 ⟨3953, 3957, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1705 :
    b6tm_00abb_evBoxOk 6 ⟨3957, 3961, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1706 :
    b6tm_00abb_evBoxOk 6 ⟨3961, 3965, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1707 :
    b6tm_00abb_evBoxOk 6 ⟨3965, 3969, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1708 :
    b6tm_00abb_evBoxOk 6 ⟨3969, 3973, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1709 :
    b6tm_00abb_evBoxOk 6 ⟨3973, 3977, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1710 :
    b6tm_00abb_evBoxOk 6 ⟨3977, 3981, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1711 :
    b6tm_00abb_evBoxOk 6 ⟨3981, 3985, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1712 :
    b6tm_00abb_evBoxOk 6 ⟨3985, 3989, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1713 :
    b6tm_00abb_evBoxOk 6 ⟨3989, 3993, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1714 :
    b6tm_00abb_evBoxOk 6 ⟨3993, 3997, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1715 :
    b6tm_00abb_evBoxOk 6 ⟨3997, 4001, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1716 :
    b6tm_00abb_evBoxOk 6 ⟨4001, 4005, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1717 :
    b6tm_00abb_evBoxOk 6 ⟨4005, 4009, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1718 :
    b6tm_00abb_evBoxOk 6 ⟨4009, 4013, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1719 :
    b6tm_00abb_evBoxOk 6 ⟨4013, 4017, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1720 :
    b6tm_00abb_evBoxOk 6 ⟨4017, 4021, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1721 :
    b6tm_00abb_evBoxOk 6 ⟨4021, 4025, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1722 :
    b6tm_00abb_evBoxOk 6 ⟨4025, 4029, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1723 :
    b6tm_00abb_evBoxOk 6 ⟨4029, 4033, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1724 :
    b6tm_00abb_evBoxOk 6 ⟨4033, 4037, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1725 :
    b6tm_00abb_evBoxOk 6 ⟨4037, 4041, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1726 :
    b6tm_00abb_evBoxOk 6 ⟨4041, 4045, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1727 :
    b6tm_00abb_evBoxOk 6 ⟨4045, 4049, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1728 :
    b6tm_00abb_evBoxOk 6 ⟨4049, 4053, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1729 :
    b6tm_00abb_evBoxOk 6 ⟨4053, 4057, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1730 :
    b6tm_00abb_evBoxOk 6 ⟨4057, 4061, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1731 :
    b6tm_00abb_evBoxOk 6 ⟨4061, 4065, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1732 :
    b6tm_00abb_evBoxOk 6 ⟨4065, 4069, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1733 :
    b6tm_00abb_evBoxOk 6 ⟨4069, 4073, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1734 :
    b6tm_00abb_evBoxOk 6 ⟨4073, 4081, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1735 :
    b6tm_00abb_evBoxOk 6 ⟨4081, 4089, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1736 :
    b6tm_00abb_evBoxOk 6 ⟨4089, 4097, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1737 :
    b6tm_00abb_evBoxOk 6 ⟨4097, 4105, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1738 :
    b6tm_00abb_evBoxOk 6 ⟨4105, 4113, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1739 :
    b6tm_00abb_evBoxOk 6 ⟨4113, 4121, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1740 :
    b6tm_00abb_evBoxOk 6 ⟨4121, 4129, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1741 :
    b6tm_00abb_evBoxOk 6 ⟨4129, 4137, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1742 :
    b6tm_00abb_evBoxOk 6 ⟨4137, 4145, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1743 :
    b6tm_00abb_evBoxOk 6 ⟨4145, 4153, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1744 :
    b6tm_00abb_evBoxOk 6 ⟨4153, 4161, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1745 :
    b6tm_00abb_evBoxOk 6 ⟨4161, 4169, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1746 :
    b6tm_00abb_evBoxOk 6 ⟨4169, 4177, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1747 :
    b6tm_00abb_evBoxOk 6 ⟨4177, 4185, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1748 :
    b6tm_00abb_evBoxOk 6 ⟨4185, 4193, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1749 :
    b6tm_00abb_evBoxOk 6 ⟨4193, 4201, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1750 :
    b6tm_00abb_evBoxOk 6 ⟨4201, 4209, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1751 :
    b6tm_00abb_evBoxOk 6 ⟨4209, 4217, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1752 :
    b6tm_00abb_evBoxOk 6 ⟨4217, 4225, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1753 :
    b6tm_00abb_evBoxOk 6 ⟨4225, 4233, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1754 :
    b6tm_00abb_evBoxOk 6 ⟨4233, 4241, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1755 :
    b6tm_00abb_evBoxOk 6 ⟨4241, 4249, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1756 :
    b6tm_00abb_evBoxOk 6 ⟨4249, 4257, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1757 :
    b6tm_00abb_evBoxOk 6 ⟨4257, 4265, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1758 :
    b6tm_00abb_evBoxOk 6 ⟨4265, 4273, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1759 :
    b6tm_00abb_evBoxOk 6 ⟨4273, 4281, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1760 :
    b6tm_00abb_evBoxOk 6 ⟨4281, 4289, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1761 :
    b6tm_00abb_evBoxOk 6 ⟨4289, 4297, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1762 :
    b6tm_00abb_evBoxOk 6 ⟨4297, 4305, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1763 :
    b6tm_00abb_evBoxOk 6 ⟨4305, 4313, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1764 :
    b6tm_00abb_evBoxOk 6 ⟨4313, 4321, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1765 :
    b6tm_00abb_evBoxOk 6 ⟨4321, 4329, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1766 :
    b6tm_00abb_evBoxOk 6 ⟨4329, 4337, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1767 :
    b6tm_00abb_evBoxOk 6 ⟨4337, 4345, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1768 :
    b6tm_00abb_evBoxOk 6 ⟨4345, 4353, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1769 :
    b6tm_00abb_evBoxOk 6 ⟨4353, 4361, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1770 :
    b6tm_00abb_evBoxOk 6 ⟨4361, 4369, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1771 :
    b6tm_00abb_evBoxOk 6 ⟨4369, 4377, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1772 :
    b6tm_00abb_evBoxOk 6 ⟨4377, 4385, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1773 :
    b6tm_00abb_evBoxOk 6 ⟨4385, 4393, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1774 :
    b6tm_00abb_evBoxOk 6 ⟨4393, 4401, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1775 :
    b6tm_00abb_evBoxOk 6 ⟨4401, 4409, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1776 :
    b6tm_00abb_evBoxOk 6 ⟨4409, 4417, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1777 :
    b6tm_00abb_evBoxOk 6 ⟨4417, 4425, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1778 :
    b6tm_00abb_evBoxOk 6 ⟨4425, 4433, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1779 :
    b6tm_00abb_evBoxOk 6 ⟨4433, 4441, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1780 :
    b6tm_00abb_evBoxOk 6 ⟨4441, 4449, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1781 :
    b6tm_00abb_evBoxOk 6 ⟨4449, 4457, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1782 :
    b6tm_00abb_evBoxOk 6 ⟨4457, 4465, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1783 :
    b6tm_00abb_evBoxOk 6 ⟨4465, 4473, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1784 :
    b6tm_00abb_evBoxOk 6 ⟨4473, 4481, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1785 :
    b6tm_00abb_evBoxOk 6 ⟨4481, 4489, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1786 :
    b6tm_00abb_evBoxOk 6 ⟨4489, 4497, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1787 :
    b6tm_00abb_evBoxOk 6 ⟨4497, 4505, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1788 :
    b6tm_00abb_evBoxOk 6 ⟨4505, 4513, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1789 :
    b6tm_00abb_evBoxOk 6 ⟨4513, 4521, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1790 :
    b6tm_00abb_evBoxOk 6 ⟨4521, 4529, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1791 :
    b6tm_00abb_evBoxOk 6 ⟨4529, 4537, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1792 :
    b6tm_00abb_evBoxOk 6 ⟨4537, 4545, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1793 :
    b6tm_00abb_evBoxOk 6 ⟨4545, 4553, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1794 :
    b6tm_00abb_evBoxOk 6 ⟨4553, 4561, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1795 :
    b6tm_00abb_evBoxOk 6 ⟨4561, 4569, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1796 :
    b6tm_00abb_evBoxOk 6 ⟨4569, 4577, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1797 :
    b6tm_00abb_evBoxOk 6 ⟨4577, 4585, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1798 :
    b6tm_00abb_evBoxOk 6 ⟨4585, 4593, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1799 :
    b6tm_00abb_evBoxOk 6 ⟨4593, 4609, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1800 :
    b6tm_00abb_evBoxOk 6 ⟨4609, 4625, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1801 :
    b6tm_00abb_evBoxOk 6 ⟨4625, 4641, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1802 :
    b6tm_00abb_evBoxOk 6 ⟨4641, 4657, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1803 :
    b6tm_00abb_evBoxOk 6 ⟨4657, 4673, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1804 :
    b6tm_00abb_evBoxOk 6 ⟨4673, 4689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1805 :
    b6tm_00abb_evBoxOk 6 ⟨4689, 4705, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1806 :
    b6tm_00abb_evBoxOk 6 ⟨4705, 4721, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1807 :
    b6tm_00abb_evBoxOk 6 ⟨4721, 4737, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1808 :
    b6tm_00abb_evBoxOk 6 ⟨4737, 4753, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1809 :
    b6tm_00abb_evBoxOk 6 ⟨4753, 4769, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1810 :
    b6tm_00abb_evBoxOk 6 ⟨4769, 4785, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1811 :
    b6tm_00abb_evBoxOk 6 ⟨4785, 4801, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1812 :
    b6tm_00abb_evBoxOk 6 ⟨4801, 4817, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1813 :
    b6tm_00abb_evBoxOk 6 ⟨4817, 4833, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1814 :
    b6tm_00abb_evBoxOk 6 ⟨4833, 4849, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1815 :
    b6tm_00abb_evBoxOk 6 ⟨4849, 4865, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1816 :
    b6tm_00abb_evBoxOk 6 ⟨4865, 4881, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1817 :
    b6tm_00abb_evBoxOk 6 ⟨4881, 4897, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1818 :
    b6tm_00abb_evBoxOk 6 ⟨4897, 4913, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1819 :
    b6tm_00abb_evBoxOk 6 ⟨4913, 4929, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1820 :
    b6tm_00abb_evBoxOk 6 ⟨4929, 4945, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1821 :
    b6tm_00abb_evBoxOk 6 ⟨4945, 4961, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1822 :
    b6tm_00abb_evBoxOk 6 ⟨4961, 4977, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1823 :
    b6tm_00abb_evBoxOk 6 ⟨4977, 4993, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1824 :
    b6tm_00abb_evBoxOk 6 ⟨4993, 5009, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1825 :
    b6tm_00abb_evBoxOk 6 ⟨5009, 5025, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1826 :
    b6tm_00abb_evBoxOk 6 ⟨5025, 5041, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1827 :
    b6tm_00abb_evBoxOk 6 ⟨5041, 5057, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1828 :
    b6tm_00abb_evBoxOk 6 ⟨5057, 5073, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1829 :
    b6tm_00abb_evBoxOk 6 ⟨5073, 5089, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1830 :
    b6tm_00abb_evBoxOk 6 ⟨5089, 5105, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1831 :
    b6tm_00abb_evBoxOk 6 ⟨5105, 5121, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1832 :
    b6tm_00abb_evBoxOk 6 ⟨5121, 5137, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1833 :
    b6tm_00abb_evBoxOk 6 ⟨5137, 5153, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1834 :
    b6tm_00abb_evBoxOk 6 ⟨5153, 5169, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1835 :
    b6tm_00abb_evBoxOk 6 ⟨5169, 5185, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1836 :
    b6tm_00abb_evBoxOk 6 ⟨5185, 5201, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1837 :
    b6tm_00abb_evBoxOk 6 ⟨5201, 5217, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1838 :
    b6tm_00abb_evBoxOk 6 ⟨5217, 5233, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1839 :
    b6tm_00abb_evBoxOk 6 ⟨5233, 5249, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1840 :
    b6tm_00abb_evBoxOk 6 ⟨5249, 5265, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1841 :
    b6tm_00abb_evBoxOk 6 ⟨5265, 5281, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1842 :
    b6tm_00abb_evBoxOk 6 ⟨5281, 5297, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1843 :
    b6tm_00abb_evBoxOk 6 ⟨5297, 5313, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1844 :
    b6tm_00abb_evBoxOk 6 ⟨5313, 5329, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1845 :
    b6tm_00abb_evBoxOk 6 ⟨5329, 5345, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1846 :
    b6tm_00abb_evBoxOk 6 ⟨5345, 5361, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1847 :
    b6tm_00abb_evBoxOk 6 ⟨5361, 5377, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1848 :
    b6tm_00abb_evBoxOk 6 ⟨5377, 5393, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1849 :
    b6tm_00abb_evBoxOk 6 ⟨5393, 5409, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1850 :
    b6tm_00abb_evBoxOk 6 ⟨5409, 5425, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1851 :
    b6tm_00abb_evBoxOk 6 ⟨5425, 5441, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1852 :
    b6tm_00abb_evBoxOk 6 ⟨5441, 5457, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1853 :
    b6tm_00abb_evBoxOk 6 ⟨5457, 5473, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1854 :
    b6tm_00abb_evBoxOk 6 ⟨5473, 5505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1855 :
    b6tm_00abb_evBoxOk 6 ⟨5505, 5537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1856 :
    b6tm_00abb_evBoxOk 6 ⟨5537, 5569, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1857 :
    b6tm_00abb_evBoxOk 6 ⟨5569, 5601, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1858 :
    b6tm_00abb_evBoxOk 6 ⟨5601, 5633, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1859 :
    b6tm_00abb_evBoxOk 6 ⟨5633, 5665, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1860 :
    b6tm_00abb_evBoxOk 6 ⟨5665, 5697, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1861 :
    b6tm_00abb_evBoxOk 6 ⟨5697, 5729, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1862 :
    b6tm_00abb_evBoxOk 6 ⟨5729, 5761, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1863 :
    b6tm_00abb_evBoxOk 6 ⟨5761, 5793, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1864 :
    b6tm_00abb_evBoxOk 6 ⟨5793, 5825, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1865 :
    b6tm_00abb_evBoxOk 6 ⟨5825, 5857, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1866 :
    b6tm_00abb_evBoxOk 6 ⟨5857, 5889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1867 :
    b6tm_00abb_evBoxOk 6 ⟨5889, 5921, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1868 :
    b6tm_00abb_evBoxOk 6 ⟨5921, 5953, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1869 :
    b6tm_00abb_evBoxOk 6 ⟨5953, 5985, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1870 :
    b6tm_00abb_evBoxOk 6 ⟨5985, 6017, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1871 :
    b6tm_00abb_evBoxOk 6 ⟨6017, 6049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1872 :
    b6tm_00abb_evBoxOk 6 ⟨6049, 6081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1873 :
    b6tm_00abb_evBoxOk 6 ⟨6081, 6113, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1874 :
    b6tm_00abb_evBoxOk 6 ⟨6113, 6145, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1875 :
    b6tm_00abb_evBoxOk 6 ⟨6145, 6177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1876 :
    b6tm_00abb_evBoxOk 6 ⟨6177, 6209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1877 :
    b6tm_00abb_evBoxOk 6 ⟨6209, 6241, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1878 :
    b6tm_00abb_evBoxOk 6 ⟨6241, 6273, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1879 :
    b6tm_00abb_evBoxOk 6 ⟨6273, 6305, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1880 :
    b6tm_00abb_evBoxOk 6 ⟨6305, 6337, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1881 :
    b6tm_00abb_evBoxOk 6 ⟨6337, 6369, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1882 :
    b6tm_00abb_evBoxOk 6 ⟨6369, 6401, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1883 :
    b6tm_00abb_evBoxOk 6 ⟨6401, 6433, 256, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1884 :
    b6tm_00abb_evBoxOk 6 ⟨6433, 6465, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1885 :
    b6tm_00abb_evBoxOk 6 ⟨6465, 6497, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1886 :
    b6tm_00abb_evBoxOk 6 ⟨6497, 6529, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1887 :
    b6tm_00abb_evBoxOk 6 ⟨6529, 6561, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1888 :
    b6tm_00abb_evBoxOk 6 ⟨6561, 6593, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1889 :
    b6tm_00abb_evBoxOk 6 ⟨6593, 6625, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1890 :
    b6tm_00abb_evBoxOk 6 ⟨6625, 6657, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1891 :
    b6tm_00abb_evBoxOk 6 ⟨6657, 6689, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1892 :
    b6tm_00abb_evBoxOk 6 ⟨6689, 6721, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1893 :
    b6tm_00abb_evBoxOk 6 ⟨6721, 6753, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1894 :
    b6tm_00abb_evBoxOk 6 ⟨6753, 6785, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1895 :
    b6tm_00abb_evBoxOk 6 ⟨6785, 6817, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1896 :
    b6tm_00abb_evBoxOk 6 ⟨6817, 6849, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1897 :
    b6tm_00abb_evBoxOk 6 ⟨6849, 6881, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1898 :
    b6tm_00abb_evBoxOk 6 ⟨6881, 6913, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1899 :
    b6tm_00abb_evBoxOk 6 ⟨6913, 6945, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1900 :
    b6tm_00abb_evBoxOk 6 ⟨6945, 6977, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1901 :
    b6tm_00abb_evBoxOk 6 ⟨6977, 7009, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1902 :
    b6tm_00abb_evBoxOk 6 ⟨7009, 7041, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1903 :
    b6tm_00abb_evBoxOk 6 ⟨7041, 7073, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1904 :
    b6tm_00abb_evBoxOk 6 ⟨7073, 7105, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1905 :
    b6tm_00abb_evBoxOk 6 ⟨7105, 7169, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1906 :
    b6tm_00abb_evBoxOk 6 ⟨7169, 7233, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1907 :
    b6tm_00abb_evBoxOk 6 ⟨7233, 7297, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1908 :
    b6tm_00abb_evBoxOk 6 ⟨7297, 7361, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1909 :
    b6tm_00abb_evBoxOk 6 ⟨7361, 7425, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1910 :
    b6tm_00abb_evBoxOk 6 ⟨7425, 7489, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1911 :
    b6tm_00abb_evBoxOk 6 ⟨7489, 7553, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1912 :
    b6tm_00abb_evBoxOk 6 ⟨7553, 7617, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1913 :
    b6tm_00abb_evBoxOk 6 ⟨7617, 7681, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1914 :
    b6tm_00abb_evBoxOk 6 ⟨7681, 7745, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1915 :
    b6tm_00abb_evBoxOk 6 ⟨7745, 7809, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1916 :
    b6tm_00abb_evBoxOk 6 ⟨7809, 7873, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1917 :
    b6tm_00abb_evBoxOk 6 ⟨7873, 7937, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1918 :
    b6tm_00abb_evBoxOk 6 ⟨7937, 8001, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1919 :
    b6tm_00abb_evBoxOk 6 ⟨8001, 8065, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1920 :
    b6tm_00abb_evBoxOk 6 ⟨8065, 8129, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1921 :
    b6tm_00abb_evBoxOk 6 ⟨8129, 8193, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1922 :
    b6tm_00abb_evBoxOk 6 ⟨8193, 8257, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1923 :
    b6tm_00abb_evBoxOk 6 ⟨8257, 8321, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1924 :
    b6tm_00abb_evBoxOk 6 ⟨8321, 8385, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1925 :
    b6tm_00abb_evBoxOk 6 ⟨8385, 8449, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1926 :
    b6tm_00abb_evBoxOk 6 ⟨8449, 8513, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1927 :
    b6tm_00abb_evBoxOk 6 ⟨8513, 8577, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1928 :
    b6tm_00abb_evBoxOk 6 ⟨8577, 8641, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1929 :
    b6tm_00abb_evBoxOk 6 ⟨8641, 8705, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1930 :
    b6tm_00abb_evBoxOk 6 ⟨8705, 8769, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1931 :
    b6tm_00abb_evBoxOk 6 ⟨8769, 8833, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1932 :
    b6tm_00abb_evBoxOk 6 ⟨8833, 8897, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1933 :
    b6tm_00abb_evBoxOk 6 ⟨8897, 8961, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1934 :
    b6tm_00abb_evBoxOk 6 ⟨8961, 9025, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1935 :
    b6tm_00abb_evBoxOk 6 ⟨9025, 9089, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1936 :
    b6tm_00abb_evBoxOk 6 ⟨9089, 9153, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1937 :
    b6tm_00abb_evBoxOk 6 ⟨9153, 9217, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1938 :
    b6tm_00abb_evBoxOk 6 ⟨9217, 9281, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1939 :
    b6tm_00abb_evBoxOk 6 ⟨9281, 9345, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1940 :
    b6tm_00abb_evBoxOk 6 ⟨9345, 9409, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1941 :
    b6tm_00abb_evBoxOk 6 ⟨9409, 9473, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1942 :
    b6tm_00abb_evBoxOk 6 ⟨9473, 9537, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1943 :
    b6tm_00abb_evBoxOk 6 ⟨9537, 9601, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1944 :
    b6tm_00abb_evBoxOk 6 ⟨9601, 9665, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1945 :
    b6tm_00abb_evBoxOk 6 ⟨9665, 9729, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1946 :
    b6tm_00abb_evBoxOk 6 ⟨9729, 9793, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1947 :
    b6tm_00abb_evBoxOk 6 ⟨9793, 9857, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1948 :
    b6tm_00abb_evBoxOk 6 ⟨9857, 9921, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1949 :
    b6tm_00abb_evBoxOk 6 ⟨9921, 9985, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1950 :
    b6tm_00abb_evBoxOk 6 ⟨9985, 10049, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1951 :
    b6tm_00abb_evBoxOk 6 ⟨10049, 10113, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1952 :
    b6tm_00abb_evBoxOk 6 ⟨10113, 10177, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1953 :
    b6tm_00abb_evBoxOk 6 ⟨10177, 10241, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1954 :
    b6tm_00abb_evBoxOk 6 ⟨10241, 10369, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1955 :
    b6tm_00abb_evBoxOk 6 ⟨10369, 10497, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1956 :
    b6tm_00abb_evBoxOk 6 ⟨10497, 10625, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1957 :
    b6tm_00abb_evBoxOk 6 ⟨10625, 10753, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1958 :
    b6tm_00abb_evBoxOk 6 ⟨10753, 10881, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1959 :
    b6tm_00abb_evBoxOk 6 ⟨10881, 11009, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1960 :
    b6tm_00abb_evBoxOk 6 ⟨11009, 11137, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1961 :
    b6tm_00abb_evBoxOk 6 ⟨11137, 11265, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1962 :
    b6tm_00abb_evBoxOk 6 ⟨11265, 11393, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1963 :
    b6tm_00abb_evBoxOk 6 ⟨11393, 11521, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1964 :
    b6tm_00abb_evBoxOk 6 ⟨11521, 11649, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1965 :
    b6tm_00abb_evBoxOk 6 ⟨11649, 11777, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1966 :
    b6tm_00abb_evBoxOk 6 ⟨11777, 11905, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1967 :
    b6tm_00abb_evBoxOk 6 ⟨11905, 12033, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1968 :
    b6tm_00abb_evBoxOk 6 ⟨12033, 12161, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1969 :
    b6tm_00abb_evBoxOk 6 ⟨12161, 12289, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1970 :
    b6tm_00abb_evBoxOk 6 ⟨12289, 12417, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1971 :
    b6tm_00abb_evBoxOk 6 ⟨12417, 12545, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1972 :
    b6tm_00abb_evBoxOk 6 ⟨12545, 12673, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1973 :
    b6tm_00abb_evBoxOk 6 ⟨12673, 12801, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1974 :
    b6tm_00abb_evBoxOk 6 ⟨12801, 12929, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1975 :
    b6tm_00abb_evBoxOk 6 ⟨12929, 13057, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1976 :
    b6tm_00abb_evBoxOk 6 ⟨13057, 13185, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1977 :
    b6tm_00abb_evBoxOk 6 ⟨13185, 13313, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1978 :
    b6tm_00abb_evBoxOk 6 ⟨13313, 13441, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1979 :
    b6tm_00abb_evBoxOk 6 ⟨13441, 13569, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1980 :
    b6tm_00abb_evBoxOk 6 ⟨13569, 13697, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1981 :
    b6tm_00abb_evBoxOk 6 ⟨13697, 13825, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1982 :
    b6tm_00abb_evBoxOk 6 ⟨13825, 13953, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1983 :
    b6tm_00abb_evBoxOk 6 ⟨13953, 14081, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1984 :
    b6tm_00abb_evBoxOk 6 ⟨14081, 14209, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1985 :
    b6tm_00abb_evBoxOk 6 ⟨14209, 14337, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1986 :
    b6tm_00abb_evBoxOk 6 ⟨14337, 14465, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1987 :
    b6tm_00abb_evBoxOk 6 ⟨14465, 14593, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1988 :
    b6tm_00abb_evBoxOk 6 ⟨14593, 14721, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1989 :
    b6tm_00abb_evBoxOk 6 ⟨14721, 14849, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1990 :
    b6tm_00abb_evBoxOk 6 ⟨14849, 14977, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1991 :
    b6tm_00abb_evBoxOk 6 ⟨14977, 15105, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1992 :
    b6tm_00abb_evBoxOk 6 ⟨30210, 30465, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_1993 :
    b6tm_00abb_evBoxOk 6 ⟨30465, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      1893 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      7 1 (b6tm_00abb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_59 <|
  hr
private theorem b6tm_00abb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2012 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      1893 256 (b6tm_00abb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_119 <|
  hr
private theorem b6tm_00abb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2072 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2012 256 (b6tm_00abb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_179 <|
  hr
private theorem b6tm_00abb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2132 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2072 256 (b6tm_00abb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_239 <|
  hr
private theorem b6tm_00abb_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2192 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2132 256 (b6tm_00abb_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_299 <|
  hr
private theorem b6tm_00abb_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2252 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2192 256 (b6tm_00abb_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_359 <|
  hr
private theorem b6tm_00abb_ev6_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2312 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2252 256 (b6tm_00abb_ev6_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_419 <|
  hr
private theorem b6tm_00abb_ev6_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2372 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2312 256 (b6tm_00abb_ev6_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_479 <|
  hr
private theorem b6tm_00abb_ev6_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4856 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2372 256 (b6tm_00abb_ev6_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_539 <|
  hr
private theorem b6tm_00abb_ev6_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2473 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4856 512 (b6tm_00abb_ev6_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_599 <|
  hr
private theorem b6tm_00abb_ev6_ok_s10 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2533 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2473 256 (b6tm_00abb_ev6_boxes_c10 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_617 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_618 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_619 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_620 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_621 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_622 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_623 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_624 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_625 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_626 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_627 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_628 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_629 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_630 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_631 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_632 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_633 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_634 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_635 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_636 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_637 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_638 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_639 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_640 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_641 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_642 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_643 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_644 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_645 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_646 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_647 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_648 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_649 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_650 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_651 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_652 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_653 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_654 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_655 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_656 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_657 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_658 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_659 <|
  hr
private theorem b6tm_00abb_ev6_ok_s11 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2618 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2533 256 (b6tm_00abb_ev6_boxes_c11 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_660 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_661 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_662 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_663 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_664 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_665 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_666 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_667 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_668 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_669 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_670 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_671 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_672 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_673 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_674 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_675 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_676 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_677 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_678 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_679 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_680 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_681 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_682 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_683 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_684 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_685 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_686 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_687 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_688 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_689 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_690 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_691 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_692 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_693 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_694 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_695 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_696 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_697 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_698 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_699 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_700 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_701 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_702 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_703 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_704 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_705 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_706 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_707 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_708 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_709 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_710 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_711 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_712 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_713 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_714 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_715 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_716 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_717 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_718 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_719 <|
  hr
private theorem b6tm_00abb_ev6_ok_s12 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2678 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2618 256 (b6tm_00abb_ev6_boxes_c12 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_720 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_721 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_722 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_723 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_724 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_725 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_726 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_727 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_728 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_729 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_730 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_731 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_732 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_733 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_734 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_735 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_736 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_737 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_738 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_739 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_740 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_741 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_742 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_743 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_744 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_745 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_746 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_747 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_748 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_749 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_750 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_751 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_752 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_753 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_754 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_755 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_756 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_757 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_758 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_759 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_760 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_761 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_762 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_763 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_764 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_765 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_766 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_767 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_768 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_769 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_770 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_771 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_772 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_773 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_774 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_775 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_776 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_777 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_778 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_779 <|
  hr
private theorem b6tm_00abb_ev6_ok_s13 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2738 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2678 256 (b6tm_00abb_ev6_boxes_c13 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_780 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_781 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_782 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_783 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_784 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_785 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_786 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_787 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_788 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_789 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_790 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_791 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_792 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_793 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_794 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_795 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_796 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_797 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_798 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_799 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_800 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_801 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_802 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_803 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_804 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_805 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_806 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_807 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_808 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_809 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_810 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_811 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_812 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_813 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_814 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_815 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_816 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_817 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_818 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_819 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_820 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_821 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_822 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_823 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_824 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_825 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_826 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_827 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_828 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_829 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_830 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_831 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_832 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_833 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_834 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_835 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_836 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_837 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_838 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_839 <|
  hr
private theorem b6tm_00abb_ev6_ok_s14 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2798 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2738 256 (b6tm_00abb_ev6_boxes_c14 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_840 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_841 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_842 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_843 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_844 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_845 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_846 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_847 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_848 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_849 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_850 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_851 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_852 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_853 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_854 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_855 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_856 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_857 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_858 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_859 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_860 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_861 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_862 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_863 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_864 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_865 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_866 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_867 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_868 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_869 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_870 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_871 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_872 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_873 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_874 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_875 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_876 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_877 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_878 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_879 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_880 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_881 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_882 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_883 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_884 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_885 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_886 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_887 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_888 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_889 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_890 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_891 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_892 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_893 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_894 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_895 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_896 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_897 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_898 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_899 <|
  hr
private theorem b6tm_00abb_ev6_ok_s15 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2858 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2798 256 (b6tm_00abb_ev6_boxes_c15 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_900 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_901 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_902 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_903 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_904 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_905 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_906 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_907 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_908 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_909 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_910 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_911 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_912 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_913 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_914 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_915 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_916 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_917 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_918 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_919 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_920 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_921 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_922 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_923 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_924 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_925 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_926 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_927 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_928 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_929 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_930 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_931 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_932 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_933 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_934 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_935 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_936 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_937 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_938 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_939 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_940 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_941 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_942 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_943 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_944 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_945 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_946 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_947 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_948 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_949 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_950 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_951 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_952 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_953 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_954 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_955 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_956 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_957 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_958 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_959 <|
  hr
private theorem b6tm_00abb_ev6_ok_s16 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2918 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2858 256 (b6tm_00abb_ev6_boxes_c16 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_960 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_961 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_962 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_963 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_964 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_965 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_966 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_967 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_968 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_969 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_970 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_971 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_972 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_973 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_974 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_975 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_976 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_977 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_978 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_979 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_980 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_981 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_982 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_983 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_984 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_985 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_986 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_987 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_988 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_989 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_990 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_991 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_992 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_993 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_994 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_995 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_996 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_997 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_998 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_999 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1000 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1001 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1002 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1003 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1004 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1005 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1006 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1007 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1008 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1009 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1010 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1011 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1012 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1013 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1014 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1015 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1016 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1017 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1018 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1019 <|
  hr
private theorem b6tm_00abb_ev6_ok_s17 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2978 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2918 256 (b6tm_00abb_ev6_boxes_c17 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1020 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1021 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1022 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1023 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1024 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1025 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1026 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1027 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1028 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1029 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1030 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1031 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1032 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1033 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1034 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1035 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1036 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1037 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1038 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1039 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1040 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1041 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1042 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1043 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1044 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1045 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1046 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1047 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1048 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1049 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1050 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1051 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1052 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1053 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1054 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1055 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1056 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1057 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1058 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1059 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1060 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1061 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1062 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1063 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1064 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1065 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1066 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1067 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1068 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1069 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1070 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1071 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1072 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1073 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1074 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1075 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1076 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1077 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1078 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1079 <|
  hr
private theorem b6tm_00abb_ev6_ok_s18 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3038 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      2978 256 (b6tm_00abb_ev6_boxes_c18 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1080 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1081 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1082 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1083 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1084 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1085 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1086 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1087 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1088 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1089 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1090 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1091 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1092 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1093 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1094 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1095 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1096 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1097 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1098 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1099 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1119 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1139 <|
  hr
private theorem b6tm_00abb_ev6_ok_s19 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3098 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3038 256 (b6tm_00abb_ev6_boxes_c19 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1179 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1199 <|
  hr
private theorem b6tm_00abb_ev6_ok_s20 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3158 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3098 256 (b6tm_00abb_ev6_boxes_c20 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1239 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1259 <|
  hr
private theorem b6tm_00abb_ev6_ok_s21 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3218 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3158 256 (b6tm_00abb_ev6_boxes_c21 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1299 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1319 <|
  hr
private theorem b6tm_00abb_ev6_ok_s22 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3278 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3218 256 (b6tm_00abb_ev6_boxes_c22 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1359 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1379 <|
  hr
private theorem b6tm_00abb_ev6_ok_s23 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3338 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3278 256 (b6tm_00abb_ev6_boxes_c23 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1419 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1439 <|
  hr
private theorem b6tm_00abb_ev6_ok_s24 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3441 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3338 256 (b6tm_00abb_ev6_boxes_c24 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1479 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1499 <|
  hr
private theorem b6tm_00abb_ev6_ok_s25 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3561 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3441 256 (b6tm_00abb_ev6_boxes_c25 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1539 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1559 <|
  hr
private theorem b6tm_00abb_ev6_ok_s26 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3681 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3561 256 (b6tm_00abb_ev6_boxes_c26 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1599 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1617 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1618 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1619 <|
  hr
private theorem b6tm_00abb_ev6_ok_s27 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3857 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3681 256 (b6tm_00abb_ev6_boxes_c27 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1620 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1621 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1622 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1623 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1624 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1625 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1626 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1627 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1628 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1629 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1630 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1631 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1632 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1633 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1634 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1635 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1636 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1637 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1638 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1639 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1640 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1641 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1642 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1643 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1644 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1645 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1646 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1647 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1648 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1649 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1650 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1651 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1652 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1653 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1654 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1655 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1656 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1657 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1658 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1659 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1660 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1661 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1662 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1663 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1664 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1665 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1666 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1667 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1668 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1669 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1670 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1671 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1672 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1673 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1674 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1675 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1676 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1677 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1678 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1679 <|
  hr
private theorem b6tm_00abb_ev6_ok_s28 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4121 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      3857 256 (b6tm_00abb_ev6_boxes_c28 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1680 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1681 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1682 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1683 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1684 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1685 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1686 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1687 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1688 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1689 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1690 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1691 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1692 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1693 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1694 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1695 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1696 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1697 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1698 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1699 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1700 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1701 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1702 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1703 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1704 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1705 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1706 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1707 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1708 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1709 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1710 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1711 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1712 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1713 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1714 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1715 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1716 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1717 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1718 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1719 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1720 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1721 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1722 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1723 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1724 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1725 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1726 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1727 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1728 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1729 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1730 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1731 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1732 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1733 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1734 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1735 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1736 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1737 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1738 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1739 <|
  hr
private theorem b6tm_00abb_ev6_ok_s29 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4609 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4121 256 (b6tm_00abb_ev6_boxes_c29 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1740 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1741 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1742 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1743 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1744 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1745 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1746 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1747 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1748 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1749 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1750 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1751 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1752 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1753 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1754 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1755 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1756 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1757 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1758 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1759 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1760 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1761 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1762 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1763 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1764 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1765 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1766 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1767 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1768 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1769 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1770 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1771 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1772 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1773 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1774 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1775 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1776 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1777 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1778 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1779 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1780 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1781 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1782 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1783 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1784 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1785 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1786 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1787 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1788 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1789 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1790 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1791 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1792 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1793 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1794 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1795 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1796 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1797 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1798 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1799 <|
  hr
private theorem b6tm_00abb_ev6_ok_s30 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      5665 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      4609 256 (b6tm_00abb_ev6_boxes_c30 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1800 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1801 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1802 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1803 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1804 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1805 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1806 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1807 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1808 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1809 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1810 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1811 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1812 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1813 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1814 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1815 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1816 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1817 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1818 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1819 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1820 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1821 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1822 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1823 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1824 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1825 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1826 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1827 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1828 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1829 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1830 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1831 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1832 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1833 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1834 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1835 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1836 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1837 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1838 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1839 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1840 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1841 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1842 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1843 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1844 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1845 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1846 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1847 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1848 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1849 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1850 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1851 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1852 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1853 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1854 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1855 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1856 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1857 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1858 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1859 <|
  hr
private theorem b6tm_00abb_ev6_ok_s31 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      8065 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      5665 256 (b6tm_00abb_ev6_boxes_c31 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1860 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1861 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1862 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1863 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1864 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1865 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1866 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1867 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1868 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1869 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1870 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1871 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1872 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1873 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1874 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1875 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1876 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1877 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1878 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1879 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1880 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1881 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1882 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1883 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1884 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1885 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1886 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1887 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1888 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1889 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1890 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1891 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1892 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1893 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1894 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1895 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1896 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1897 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1898 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1899 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1900 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1901 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1902 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1903 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1904 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1905 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1906 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1907 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1908 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1909 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1910 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1911 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1912 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1913 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1914 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1915 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1916 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1917 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1918 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1919 <|
  hr
private theorem b6tm_00abb_ev6_ok_s32 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      13569 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      8065 256 (b6tm_00abb_ev6_boxes_c32 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1920 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1921 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1922 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1923 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1924 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1925 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1926 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1927 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1928 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1929 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1930 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1931 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1932 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1933 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1934 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1935 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1936 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1937 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1938 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1939 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1940 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1941 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1942 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1943 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1944 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1945 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1946 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1947 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1948 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1949 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1950 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1951 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1952 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1953 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1954 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1955 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1956 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1957 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1958 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1959 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1960 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1961 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1962 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1963 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1964 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1965 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1966 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1967 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1968 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1969 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1970 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1971 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1972 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1973 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1974 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1975 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1976 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1977 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1978 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1979 <|
  hr
private theorem b6tm_00abb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      13569 256 b6tm_00abb_ev6_boxes_c33 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1980 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1981 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1982 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1983 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1984 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1985 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1986 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1987 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1988 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1989 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1990 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1991 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1992 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_ev6_1993 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6tm_00abb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_m11 b6tm_00abb_m12 b6tm_00abb_m22
      b6tm_00abb_m11Col b6tm_00abb_m12Col b6tm_00abb_m22Col
      b6tm_00abb_hsI b6tm_00abb_hσI b6tm_00abb_heI
      6 60 1
      7 1 b6tm_00abb_ev6_boxes = true :=
  b6tm_00abb_ev6_ok_s0 <|
  b6tm_00abb_ev6_ok_s1 <|
  b6tm_00abb_ev6_ok_s2 <|
  b6tm_00abb_ev6_ok_s3 <|
  b6tm_00abb_ev6_ok_s4 <|
  b6tm_00abb_ev6_ok_s5 <|
  b6tm_00abb_ev6_ok_s6 <|
  b6tm_00abb_ev6_ok_s7 <|
  b6tm_00abb_ev6_ok_s8 <|
  b6tm_00abb_ev6_ok_s9 <|
  b6tm_00abb_ev6_ok_s10 <|
  b6tm_00abb_ev6_ok_s11 <|
  b6tm_00abb_ev6_ok_s12 <|
  b6tm_00abb_ev6_ok_s13 <|
  b6tm_00abb_ev6_ok_s14 <|
  b6tm_00abb_ev6_ok_s15 <|
  b6tm_00abb_ev6_ok_s16 <|
  b6tm_00abb_ev6_ok_s17 <|
  b6tm_00abb_ev6_ok_s18 <|
  b6tm_00abb_ev6_ok_s19 <|
  b6tm_00abb_ev6_ok_s20 <|
  b6tm_00abb_ev6_ok_s21 <|
  b6tm_00abb_ev6_ok_s22 <|
  b6tm_00abb_ev6_ok_s23 <|
  b6tm_00abb_ev6_ok_s24 <|
  b6tm_00abb_ev6_ok_s25 <|
  b6tm_00abb_ev6_ok_s26 <|
  b6tm_00abb_ev6_ok_s27 <|
  b6tm_00abb_ev6_ok_s28 <|
  b6tm_00abb_ev6_ok_s29 <|
  b6tm_00abb_ev6_ok_s30 <|
  b6tm_00abb_ev6_ok_s31 <|
  b6tm_00abb_ev6_ok_s32 <|
  b6tm_00abb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
