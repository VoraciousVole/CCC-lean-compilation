import FormalCCC.Structure.Types
import FormalCCC.Structure.Pillar1
import FormalCCC.Structure.Pillar2
import FormalCCC.Structure.Pillar3
import FormalCCC.Structure.Pillar4
import FormalCCC.Structure.CitationGraph
import FormalCCC.Structure.InBriefMap

/-!
Top-level structural verification module aggregating all 2,865 Catechism
paragraphs, 3,314 citation edges, and 81 In-Brief blocks (548 nodes).
Auto-generated deterministically by `scripts/generate_structure_lean.py`.
-/

namespace FormalCCC.Structure

def allParagraphChunks : List (List ParagraphNode) := [p1Nodes, p2Nodes, p3Nodes, p4Nodes]
def allParagraphNodes : List ParagraphNode := allParagraphChunks.flatten

theorem allParagraphNodes_len : allParagraphNodes.length = 2865 := by
  rw [allParagraphNodes, length_flatten_sum, allParagraphChunks]
  simp [p1Nodes_len, p2Nodes_len, p3Nodes_len, p4Nodes_len]

theorem allParagraphNodes_consec : isConsecutiveFrom 1 allParagraphNodes = true := by
  rw [allParagraphNodes, isConsecutiveFrom_flatten, allParagraphChunks]
  simp [chunksConsecutiveFrom, p1Nodes_consec, p2Nodes_consec, p3Nodes_consec, p4Nodes_consec,
    p1Nodes_len, p2Nodes_len, p3Nodes_len]

theorem allParagraphNodes_nodup : allParagraphNodes.Nodup :=
  isConsecutiveFrom_nodup 1 allParagraphNodes allParagraphNodes_consec

theorem allParagraphNodes_ids_nodup : (allParagraphNodes.map (·.cccId)).Nodup :=
  isConsecutiveFrom_nodup_ids 1 allParagraphNodes allParagraphNodes_consec

theorem allParagraphNodes_complete :
    ∀ k, 1 ≤ k → k ≤ 2865 → ∃ n ∈ allParagraphNodes, n.cccId = k := by
  intro k hk1 hk2
  have h := isConsecutiveFrom_complete 1 allParagraphNodes allParagraphNodes_consec k hk1
  rw [allParagraphNodes_len] at h
  exact h (by omega)

theorem allParagraphNodes_valid : allParagraphNodes.all nodeValid = true := by
  rw [allParagraphNodes, all_flatten, allParagraphChunks]
  simp [p1Nodes_valid, p2Nodes_valid, p3Nodes_valid, p4Nodes_valid]

theorem allParagraphNodes_inBrief_count : allParagraphNodes.countP (·.isInBrief) = 548 := by
  rw [allParagraphNodes, countP_flatten, allParagraphChunks]
  simp [p1Nodes_ibCount, p2Nodes_ibCount, p3Nodes_ibCount, p4Nodes_ibCount]

theorem allParagraphNodes_nonInBrief_empty_summarizes :
    ∀ n ∈ allParagraphNodes, n.isInBrief = false → n.summarizesBodyIds = [] :=
  fun n hn hnb => nodeValid_nonInBrief_empty_summarizes n (all_all_mem allParagraphNodes_valid n hn) hnb

theorem allParagraphNodes_inBrief_nonEmpty_summarizes :
    ∀ n ∈ allParagraphNodes, n.isInBrief = true → n.summarizesBodyIds ≠ [] :=
  fun n hn hib => nodeValid_inBrief_nonEmpty_summarizes n (all_all_mem allParagraphNodes_valid n hn) hib

private theorem p1_ib_seg_00 : ([[44, 45, 46, 47, 48, 49]] : List (List Nat)).flatten = ([inBriefBlock_01.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_01 : ([[68, 69, 70, 71, 72, 73, 96, 97, 98, 99, 100]] : List (List Nat)).flatten = ([inBriefBlock_02.inBriefIds, inBriefBlock_03.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_02 : ([[134, 135, 136, 137, 138, 139, 140, 141]] : List (List Nat)).flatten = ([inBriefBlock_04.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_03 : ([[176, 177, 178, 179, 180, 181, 182, 183, 184]] : List (List Nat)).flatten = ([inBriefBlock_05.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_04 : ([[228, 229, 230, 231]] : List (List Nat)).flatten = ([inBriefBlock_06.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_05 : ([[261, 262, 263, 264, 265, 266, 267, 275, 276, 277, 278]] : List (List Nat)).flatten = ([inBriefBlock_07.inBriefIds, inBriefBlock_08.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_06 : ([[315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 350], [351, 352, 353, 354, 380, 381, 382, 383, 384]] : List (List Nat)).flatten = ([inBriefBlock_09.inBriefIds, inBriefBlock_10.inBriefIds, inBriefBlock_11.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_07 : ([[413, 414, 415, 416, 417, 418, 419, 420, 421]] : List (List Nat)).flatten = ([inBriefBlock_12.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_08 : ([[452, 453, 454, 455, 479, 480, 481, 482, 483]] : List (List Nat)).flatten = ([inBriefBlock_13.inBriefIds, inBriefBlock_14.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_09 : ([[508, 509, 510, 511]] : List (List Nat)).flatten = ([inBriefBlock_15.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_10 : ([[561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 592, 593, 594]] : List (List Nat)).flatten = ([inBriefBlock_16.inBriefIds, inBriefBlock_17.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_11 : ([[619, 620, 621, 622, 623, 629, 630, 636, 637]] : List (List Nat)).flatten = ([inBriefBlock_18.inBriefIds, inBriefBlock_19.inBriefIds, inBriefBlock_20.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_12 : ([[656, 657, 658, 665, 666, 667, 680, 681, 682]] : List (List Nat)).flatten = ([inBriefBlock_21.inBriefIds, inBriefBlock_22.inBriefIds, inBriefBlock_23.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_13 : ([[742, 743, 744, 745, 746, 747]] : List (List Nat)).flatten = ([inBriefBlock_24.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_14 : ([[777, 778, 779, 780]] : List (List Nat)).flatten = ([inBriefBlock_25.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_15 : ([[802, 803, 804, 805, 806, 807, 808, 809, 810]] : List (List Nat)).flatten = ([inBriefBlock_26.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_16 : ([[866, 867, 868, 869, 870]] : List (List Nat)).flatten = ([inBriefBlock_27.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_17 : ([[934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945]] : List (List Nat)).flatten = ([inBriefBlock_28.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_18 : ([[960, 961, 962, 973, 974, 975, 984, 985, 986, 987]] : List (List Nat)).flatten = ([inBriefBlock_29.inBriefIds, inBriefBlock_30.inBriefIds, inBriefBlock_31.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_19 : ([[1015, 1016, 1017, 1018, 1019]] : List (List Nat)).flatten = ([inBriefBlock_32.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p1_ib_seg_20 : ([[1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060]] : List (List Nat)).flatten = ([inBriefBlock_33.inBriefIds] : List (List Nat)).flatten := rfl

private theorem p1_ib_parity :
    (pillar1Blocks.map (·.inBriefIds)).flatten = ibIdsOf p1Nodes := by
  rw [p1Nodes_ibIds]
  symm
  refine flatten_eq_of_segments _ _
    [([[44, 45, 46, 47, 48, 49]] : List (List Nat)), ([[68, 69, 70, 71, 72, 73, 96, 97, 98, 99, 100]] : List (List Nat)), ([[134, 135, 136, 137, 138, 139, 140, 141]] : List (List Nat)), ([[176, 177, 178, 179, 180, 181, 182, 183, 184]] : List (List Nat)), ([[228, 229, 230, 231]] : List (List Nat)), ([[261, 262, 263, 264, 265, 266, 267, 275, 276, 277, 278]] : List (List Nat)), ([[315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 350], [351, 352, 353, 354, 380, 381, 382, 383, 384]] : List (List Nat)), ([[413, 414, 415, 416, 417, 418, 419, 420, 421]] : List (List Nat)), ([[452, 453, 454, 455, 479, 480, 481, 482, 483]] : List (List Nat)), ([[508, 509, 510, 511]] : List (List Nat)), ([[561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 592, 593, 594]] : List (List Nat)), ([[619, 620, 621, 622, 623, 629, 630, 636, 637]] : List (List Nat)), ([[656, 657, 658, 665, 666, 667, 680, 681, 682]] : List (List Nat)), ([[742, 743, 744, 745, 746, 747]] : List (List Nat)), ([[777, 778, 779, 780]] : List (List Nat)), ([[802, 803, 804, 805, 806, 807, 808, 809, 810]] : List (List Nat)), ([[866, 867, 868, 869, 870]] : List (List Nat)), ([[934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945]] : List (List Nat)), ([[960, 961, 962, 973, 974, 975, 984, 985, 986, 987]] : List (List Nat)), ([[1015, 1016, 1017, 1018, 1019]] : List (List Nat)), ([[1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060]] : List (List Nat))]
    [([inBriefBlock_01.inBriefIds] : List (List Nat)), ([inBriefBlock_02.inBriefIds, inBriefBlock_03.inBriefIds] : List (List Nat)), ([inBriefBlock_04.inBriefIds] : List (List Nat)), ([inBriefBlock_05.inBriefIds] : List (List Nat)), ([inBriefBlock_06.inBriefIds] : List (List Nat)), ([inBriefBlock_07.inBriefIds, inBriefBlock_08.inBriefIds] : List (List Nat)), ([inBriefBlock_09.inBriefIds, inBriefBlock_10.inBriefIds, inBriefBlock_11.inBriefIds] : List (List Nat)), ([inBriefBlock_12.inBriefIds] : List (List Nat)), ([inBriefBlock_13.inBriefIds, inBriefBlock_14.inBriefIds] : List (List Nat)), ([inBriefBlock_15.inBriefIds] : List (List Nat)), ([inBriefBlock_16.inBriefIds, inBriefBlock_17.inBriefIds] : List (List Nat)), ([inBriefBlock_18.inBriefIds, inBriefBlock_19.inBriefIds, inBriefBlock_20.inBriefIds] : List (List Nat)), ([inBriefBlock_21.inBriefIds, inBriefBlock_22.inBriefIds, inBriefBlock_23.inBriefIds] : List (List Nat)), ([inBriefBlock_24.inBriefIds] : List (List Nat)), ([inBriefBlock_25.inBriefIds] : List (List Nat)), ([inBriefBlock_26.inBriefIds] : List (List Nat)), ([inBriefBlock_27.inBriefIds] : List (List Nat)), ([inBriefBlock_28.inBriefIds] : List (List Nat)), ([inBriefBlock_29.inBriefIds, inBriefBlock_30.inBriefIds, inBriefBlock_31.inBriefIds] : List (List Nat)), ([inBriefBlock_32.inBriefIds] : List (List Nat)), ([inBriefBlock_33.inBriefIds] : List (List Nat))]
    rfl rfl ?_
  simp only [List.map_cons, List.map_nil, p1_ib_seg_00, p1_ib_seg_01, p1_ib_seg_02, p1_ib_seg_03, p1_ib_seg_04, p1_ib_seg_05, p1_ib_seg_06, p1_ib_seg_07, p1_ib_seg_08, p1_ib_seg_09, p1_ib_seg_10, p1_ib_seg_11, p1_ib_seg_12, p1_ib_seg_13, p1_ib_seg_14, p1_ib_seg_15, p1_ib_seg_16, p1_ib_seg_17, p1_ib_seg_18, p1_ib_seg_19, p1_ib_seg_20]

private theorem p2_ib_seg_00 : ([[1110, 1111, 1112]] : List (List Nat)).flatten = ([inBriefBlock_34.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_01 : ([[1131, 1132, 1133, 1134]] : List (List Nat)).flatten = ([inBriefBlock_35.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_02 : ([[1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1207, 1208, 1209]] : List (List Nat)).flatten = ([inBriefBlock_36.inBriefIds, inBriefBlock_37.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_03 : ([[]] : List (List Nat)).flatten = ([] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_04 : ([[1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1315], [1316, 1317, 1318, 1319, 1320, 1321]] : List (List Nat)).flatten = ([inBriefBlock_38.inBriefIds, inBriefBlock_39.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_05 : ([[1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415], [1416, 1417, 1418, 1419]] : List (List Nat)).flatten = ([inBriefBlock_40.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_06 : ([[1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498]] : List (List Nat)).flatten = ([inBriefBlock_41.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_07 : ([[1526, 1527, 1528, 1529, 1530, 1531, 1532]] : List (List Nat)).flatten = ([inBriefBlock_42.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_08 : ([[1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600]] : List (List Nat)).flatten = ([inBriefBlock_43.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p2_ib_seg_09 : ([[1659, 1660, 1661, 1662, 1663, 1664, 1665], [1666, 1677, 1678, 1679]] : List (List Nat)).flatten = ([inBriefBlock_44.inBriefIds, inBriefBlock_45.inBriefIds] : List (List Nat)).flatten := rfl

private theorem p2_ib_parity :
    (pillar2Blocks.map (·.inBriefIds)).flatten = ibIdsOf p2Nodes := by
  rw [p2Nodes_ibIds]
  symm
  refine flatten_eq_of_segments _ _
    [([[1110, 1111, 1112]] : List (List Nat)), ([[1131, 1132, 1133, 1134]] : List (List Nat)), ([[1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1207, 1208, 1209]] : List (List Nat)), ([[]] : List (List Nat)), ([[1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1315], [1316, 1317, 1318, 1319, 1320, 1321]] : List (List Nat)), ([[1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415], [1416, 1417, 1418, 1419]] : List (List Nat)), ([[1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498]] : List (List Nat)), ([[1526, 1527, 1528, 1529, 1530, 1531, 1532]] : List (List Nat)), ([[1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600]] : List (List Nat)), ([[1659, 1660, 1661, 1662, 1663, 1664, 1665], [1666, 1677, 1678, 1679]] : List (List Nat))]
    [([inBriefBlock_34.inBriefIds] : List (List Nat)), ([inBriefBlock_35.inBriefIds] : List (List Nat)), ([inBriefBlock_36.inBriefIds, inBriefBlock_37.inBriefIds] : List (List Nat)), ([] : List (List Nat)), ([inBriefBlock_38.inBriefIds, inBriefBlock_39.inBriefIds] : List (List Nat)), ([inBriefBlock_40.inBriefIds] : List (List Nat)), ([inBriefBlock_41.inBriefIds] : List (List Nat)), ([inBriefBlock_42.inBriefIds] : List (List Nat)), ([inBriefBlock_43.inBriefIds] : List (List Nat)), ([inBriefBlock_44.inBriefIds, inBriefBlock_45.inBriefIds] : List (List Nat))]
    rfl rfl ?_
  simp only [List.map_cons, List.map_nil, p2_ib_seg_00, p2_ib_seg_01, p2_ib_seg_02, p2_ib_seg_03, p2_ib_seg_04, p2_ib_seg_05, p2_ib_seg_06, p2_ib_seg_07, p2_ib_seg_08, p2_ib_seg_09]

private theorem p3_ib_seg_00 : ([[1710, 1711, 1712, 1713, 1714, 1715, 1725, 1726, 1727, 1728, 1729]] : List (List Nat)).flatten = ([inBriefBlock_46.inBriefIds, inBriefBlock_47.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_01 : ([[1743, 1744, 1745, 1746, 1747, 1748, 1757, 1758, 1759, 1760, 1761, 1771, 1772, 1773, 1774, 1775]] : List (List Nat)).flatten = ([inBriefBlock_48.inBriefIds, inBriefBlock_49.inBriefIds, inBriefBlock_50.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_02 : ([[1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840], [1841, 1842, 1843, 1844, 1845, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1890], [1891, 1892, 1893, 1894, 1895, 1896, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927]] : List (List Nat)).flatten = ([inBriefBlock_51.inBriefIds, inBriefBlock_52.inBriefIds, inBriefBlock_53.inBriefIds, inBriefBlock_54.inBriefIds, inBriefBlock_55.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_03 : ([[1943, 1944, 1945, 1946, 1947, 1948, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986]] : List (List Nat)).flatten = ([inBriefBlock_56.inBriefIds, inBriefBlock_57.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_04 : ([[2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025, 2026, 2027, 2028, 2029]] : List (List Nat)).flatten = ([inBriefBlock_58.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_05 : ([[2047, 2048, 2049, 2050, 2051, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082]] : List (List Nat)).flatten = ([inBriefBlock_59.inBriefIds, inBriefBlock_60.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_06 : ([[2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140], [2141, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2167, 2189, 2190], [2191, 2192, 2193, 2194, 2195]] : List (List Nat)).flatten = ([inBriefBlock_61.inBriefIds, inBriefBlock_62.inBriefIds, inBriefBlock_63.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_07 : ([[2247, 2248, 2249, 2250, 2251, 2252, 2253, 2254, 2255, 2256, 2257]] : List (List Nat)).flatten = ([inBriefBlock_64.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_08 : ([[2318, 2319, 2320, 2321, 2322, 2323, 2324, 2325, 2326, 2327, 2328, 2329, 2330]] : List (List Nat)).flatten = ([inBriefBlock_65.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_09 : ([[]] : List (List Nat)).flatten = ([] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_10 : ([[2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400]] : List (List Nat)).flatten = ([inBriefBlock_66.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_11 : ([[2450, 2451, 2452, 2453, 2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463]] : List (List Nat)).flatten = ([inBriefBlock_67.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_12 : ([[2504, 2505, 2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2528, 2529, 2530, 2531, 2532, 2533]] : List (List Nat)).flatten = ([inBriefBlock_68.inBriefIds, inBriefBlock_69.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p3_ib_seg_13 : ([[2551, 2552, 2553, 2554, 2555, 2556, 2557]] : List (List Nat)).flatten = ([inBriefBlock_70.inBriefIds] : List (List Nat)).flatten := rfl

private theorem p3_ib_parity :
    (pillar3Blocks.map (·.inBriefIds)).flatten = ibIdsOf p3Nodes := by
  rw [p3Nodes_ibIds]
  symm
  refine flatten_eq_of_segments _ _
    [([[1710, 1711, 1712, 1713, 1714, 1715, 1725, 1726, 1727, 1728, 1729]] : List (List Nat)), ([[1743, 1744, 1745, 1746, 1747, 1748, 1757, 1758, 1759, 1760, 1761, 1771, 1772, 1773, 1774, 1775]] : List (List Nat)), ([[1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840], [1841, 1842, 1843, 1844, 1845, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1890], [1891, 1892, 1893, 1894, 1895, 1896, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927]] : List (List Nat)), ([[1943, 1944, 1945, 1946, 1947, 1948, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986]] : List (List Nat)), ([[2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025, 2026, 2027, 2028, 2029]] : List (List Nat)), ([[2047, 2048, 2049, 2050, 2051, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082]] : List (List Nat)), ([[2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140], [2141, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2167, 2189, 2190], [2191, 2192, 2193, 2194, 2195]] : List (List Nat)), ([[2247, 2248, 2249, 2250, 2251, 2252, 2253, 2254, 2255, 2256, 2257]] : List (List Nat)), ([[2318, 2319, 2320, 2321, 2322, 2323, 2324, 2325, 2326, 2327, 2328, 2329, 2330]] : List (List Nat)), ([[]] : List (List Nat)), ([[2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400]] : List (List Nat)), ([[2450, 2451, 2452, 2453, 2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463]] : List (List Nat)), ([[2504, 2505, 2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2528, 2529, 2530, 2531, 2532, 2533]] : List (List Nat)), ([[2551, 2552, 2553, 2554, 2555, 2556, 2557]] : List (List Nat))]
    [([inBriefBlock_46.inBriefIds, inBriefBlock_47.inBriefIds] : List (List Nat)), ([inBriefBlock_48.inBriefIds, inBriefBlock_49.inBriefIds, inBriefBlock_50.inBriefIds] : List (List Nat)), ([inBriefBlock_51.inBriefIds, inBriefBlock_52.inBriefIds, inBriefBlock_53.inBriefIds, inBriefBlock_54.inBriefIds, inBriefBlock_55.inBriefIds] : List (List Nat)), ([inBriefBlock_56.inBriefIds, inBriefBlock_57.inBriefIds] : List (List Nat)), ([inBriefBlock_58.inBriefIds] : List (List Nat)), ([inBriefBlock_59.inBriefIds, inBriefBlock_60.inBriefIds] : List (List Nat)), ([inBriefBlock_61.inBriefIds, inBriefBlock_62.inBriefIds, inBriefBlock_63.inBriefIds] : List (List Nat)), ([inBriefBlock_64.inBriefIds] : List (List Nat)), ([inBriefBlock_65.inBriefIds] : List (List Nat)), ([] : List (List Nat)), ([inBriefBlock_66.inBriefIds] : List (List Nat)), ([inBriefBlock_67.inBriefIds] : List (List Nat)), ([inBriefBlock_68.inBriefIds, inBriefBlock_69.inBriefIds] : List (List Nat)), ([inBriefBlock_70.inBriefIds] : List (List Nat))]
    rfl rfl ?_
  simp only [List.map_cons, List.map_nil, p3_ib_seg_00, p3_ib_seg_01, p3_ib_seg_02, p3_ib_seg_03, p3_ib_seg_04, p3_ib_seg_05, p3_ib_seg_06, p3_ib_seg_07, p3_ib_seg_08, p3_ib_seg_09, p3_ib_seg_10, p3_ib_seg_11, p3_ib_seg_12, p3_ib_seg_13]

private theorem p4_ib_seg_00 : ([[2590, 2591, 2592, 2593, 2594, 2595, 2596, 2597]] : List (List Nat)).flatten = ([inBriefBlock_71.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p4_ib_seg_01 : ([[2620, 2621, 2622, 2644, 2645, 2646, 2647, 2648, 2649]] : List (List Nat)).flatten = ([inBriefBlock_72.inBriefIds, inBriefBlock_73.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p4_ib_seg_02 : ([[2661, 2662, 2680, 2681, 2682, 2692, 2693, 2694, 2695, 2696]] : List (List Nat)).flatten = ([inBriefBlock_74.inBriefIds, inBriefBlock_75.inBriefIds, inBriefBlock_76.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p4_ib_seg_03 : ([[2720, 2721, 2722, 2723, 2724, 2752, 2753, 2754, 2755, 2756, 2757], [2758, 2773, 2774, 2775, 2776, 2797, 2798, 2799, 2800, 2801, 2802]] : List (List Nat)).flatten = ([inBriefBlock_77.inBriefIds, inBriefBlock_78.inBriefIds, inBriefBlock_79.inBriefIds, inBriefBlock_80.inBriefIds] : List (List Nat)).flatten := rfl
private theorem p4_ib_seg_04 : ([[2857], [2858, 2859, 2860, 2861, 2862, 2863, 2864, 2865]] : List (List Nat)).flatten = ([inBriefBlock_81.inBriefIds] : List (List Nat)).flatten := rfl

private theorem p4_ib_parity :
    (pillar4Blocks.map (·.inBriefIds)).flatten = ibIdsOf p4Nodes := by
  rw [p4Nodes_ibIds]
  symm
  refine flatten_eq_of_segments _ _
    [([[2590, 2591, 2592, 2593, 2594, 2595, 2596, 2597]] : List (List Nat)), ([[2620, 2621, 2622, 2644, 2645, 2646, 2647, 2648, 2649]] : List (List Nat)), ([[2661, 2662, 2680, 2681, 2682, 2692, 2693, 2694, 2695, 2696]] : List (List Nat)), ([[2720, 2721, 2722, 2723, 2724, 2752, 2753, 2754, 2755, 2756, 2757], [2758, 2773, 2774, 2775, 2776, 2797, 2798, 2799, 2800, 2801, 2802]] : List (List Nat)), ([[2857], [2858, 2859, 2860, 2861, 2862, 2863, 2864, 2865]] : List (List Nat))]
    [([inBriefBlock_71.inBriefIds] : List (List Nat)), ([inBriefBlock_72.inBriefIds, inBriefBlock_73.inBriefIds] : List (List Nat)), ([inBriefBlock_74.inBriefIds, inBriefBlock_75.inBriefIds, inBriefBlock_76.inBriefIds] : List (List Nat)), ([inBriefBlock_77.inBriefIds, inBriefBlock_78.inBriefIds, inBriefBlock_79.inBriefIds, inBriefBlock_80.inBriefIds] : List (List Nat)), ([inBriefBlock_81.inBriefIds] : List (List Nat))]
    rfl rfl ?_
  simp only [List.map_cons, List.map_nil, p4_ib_seg_00, p4_ib_seg_01, p4_ib_seg_02, p4_ib_seg_03, p4_ib_seg_04]

theorem allInBriefBlocks_parity :
    (allInBriefBlocks.map (·.inBriefIds)).flatten = ibIdsOf allParagraphNodes := by
  rw [allInBriefBlocks, List.map_flatten, flatten_flatten, allInBriefBlockGroups,
    allParagraphNodes, ibIdsOf_flatten, allParagraphChunks]
  simp only [List.map_cons, List.map_nil, p1_ib_parity, p2_ib_parity, p3_ib_parity, p4_ib_parity]

private theorem p1Chunk00_edges_eq : p1Chunk00.flatMap nodeEdges = p1EdgeChunk00 := Eq.refl _
private theorem p1Chunk01_edges_eq : p1Chunk01.flatMap nodeEdges = p1EdgeChunk01 := Eq.refl _
private theorem p1Chunk02_edges_eq : p1Chunk02.flatMap nodeEdges = p1EdgeChunk02 := Eq.refl _
private theorem p1Chunk03_edges_eq : p1Chunk03.flatMap nodeEdges = p1EdgeChunk03 := Eq.refl _
private theorem p1Chunk04_edges_eq : p1Chunk04.flatMap nodeEdges = p1EdgeChunk04 := Eq.refl _
private theorem p1Chunk05_edges_eq : p1Chunk05.flatMap nodeEdges = p1EdgeChunk05 := Eq.refl _
private theorem p1Chunk06_edges_eq : p1Chunk06.flatMap nodeEdges = p1EdgeChunk06 := Eq.refl _
private theorem p1Chunk07_edges_eq : p1Chunk07.flatMap nodeEdges = p1EdgeChunk07 := Eq.refl _
private theorem p1Chunk08_edges_eq : p1Chunk08.flatMap nodeEdges = p1EdgeChunk08 := Eq.refl _
private theorem p1Chunk09_edges_eq : p1Chunk09.flatMap nodeEdges = p1EdgeChunk09 := Eq.refl _
private theorem p1Chunk10_edges_eq : p1Chunk10.flatMap nodeEdges = p1EdgeChunk10 := Eq.refl _
private theorem p1Chunk11_edges_eq : p1Chunk11.flatMap nodeEdges = p1EdgeChunk11 := Eq.refl _
private theorem p1Chunk12_edges_eq : p1Chunk12.flatMap nodeEdges = p1EdgeChunk12 := Eq.refl _
private theorem p1Chunk13_edges_eq : p1Chunk13.flatMap nodeEdges = p1EdgeChunk13 := Eq.refl _
private theorem p1Chunk14_edges_eq : p1Chunk14.flatMap nodeEdges = p1EdgeChunk14 := Eq.refl _
private theorem p1Chunk15_edges_eq : p1Chunk15.flatMap nodeEdges = p1EdgeChunk15 := Eq.refl _
private theorem p1Chunk16_edges_eq : p1Chunk16.flatMap nodeEdges = p1EdgeChunk16 := Eq.refl _
private theorem p1Chunk17_edges_eq : p1Chunk17.flatMap nodeEdges = p1EdgeChunk17 := Eq.refl _
private theorem p1Chunk18_edges_eq : p1Chunk18.flatMap nodeEdges = p1EdgeChunk18 := Eq.refl _
private theorem p1Chunk19_edges_eq : p1Chunk19.flatMap nodeEdges = p1EdgeChunk19 := Eq.refl _
private theorem p1Chunk20_edges_eq : p1Chunk20.flatMap nodeEdges = p1EdgeChunk20 := Eq.refl _
private theorem p1Chunk21_edges_eq : p1Chunk21.flatMap nodeEdges = p1EdgeChunk21 := Eq.refl _

private theorem p1_edges_parity : p1CitationEdges = p1Nodes.flatMap nodeEdges := by
  rw [p1CitationEdges, p1EdgeChunks, p1Nodes, flatMap_flatten, p1Chunks]
  simp only [List.map_cons, List.map_nil, p1Chunk00_edges_eq, p1Chunk01_edges_eq, p1Chunk02_edges_eq, p1Chunk03_edges_eq, p1Chunk04_edges_eq, p1Chunk05_edges_eq, p1Chunk06_edges_eq, p1Chunk07_edges_eq, p1Chunk08_edges_eq, p1Chunk09_edges_eq, p1Chunk10_edges_eq, p1Chunk11_edges_eq, p1Chunk12_edges_eq, p1Chunk13_edges_eq, p1Chunk14_edges_eq, p1Chunk15_edges_eq, p1Chunk16_edges_eq, p1Chunk17_edges_eq, p1Chunk18_edges_eq, p1Chunk19_edges_eq, p1Chunk20_edges_eq, p1Chunk21_edges_eq]

private theorem p2Chunk00_edges_eq : p2Chunk00.flatMap nodeEdges = p2EdgeChunk00 := Eq.refl _
private theorem p2Chunk01_edges_eq : p2Chunk01.flatMap nodeEdges = p2EdgeChunk01 := Eq.refl _
private theorem p2Chunk02_edges_eq : p2Chunk02.flatMap nodeEdges = p2EdgeChunk02 := Eq.refl _
private theorem p2Chunk03_edges_eq : p2Chunk03.flatMap nodeEdges = p2EdgeChunk03 := Eq.refl _
private theorem p2Chunk04_edges_eq : p2Chunk04.flatMap nodeEdges = p2EdgeChunk04 := Eq.refl _
private theorem p2Chunk05_edges_eq : p2Chunk05.flatMap nodeEdges = p2EdgeChunk05 := Eq.refl _
private theorem p2Chunk06_edges_eq : p2Chunk06.flatMap nodeEdges = p2EdgeChunk06 := Eq.refl _
private theorem p2Chunk07_edges_eq : p2Chunk07.flatMap nodeEdges = p2EdgeChunk07 := Eq.refl _
private theorem p2Chunk08_edges_eq : p2Chunk08.flatMap nodeEdges = p2EdgeChunk08 := Eq.refl _
private theorem p2Chunk09_edges_eq : p2Chunk09.flatMap nodeEdges = p2EdgeChunk09 := Eq.refl _
private theorem p2Chunk10_edges_eq : p2Chunk10.flatMap nodeEdges = p2EdgeChunk10 := Eq.refl _
private theorem p2Chunk11_edges_eq : p2Chunk11.flatMap nodeEdges = p2EdgeChunk11 := Eq.refl _
private theorem p2Chunk12_edges_eq : p2Chunk12.flatMap nodeEdges = p2EdgeChunk12 := Eq.refl _

private theorem p2_edges_parity : p2CitationEdges = p2Nodes.flatMap nodeEdges := by
  rw [p2CitationEdges, p2EdgeChunks, p2Nodes, flatMap_flatten, p2Chunks]
  simp only [List.map_cons, List.map_nil, p2Chunk00_edges_eq, p2Chunk01_edges_eq, p2Chunk02_edges_eq, p2Chunk03_edges_eq, p2Chunk04_edges_eq, p2Chunk05_edges_eq, p2Chunk06_edges_eq, p2Chunk07_edges_eq, p2Chunk08_edges_eq, p2Chunk09_edges_eq, p2Chunk10_edges_eq, p2Chunk11_edges_eq, p2Chunk12_edges_eq]

private theorem p3Chunk00_edges_eq : p3Chunk00.flatMap nodeEdges = p3EdgeChunk00 := Eq.refl _
private theorem p3Chunk01_edges_eq : p3Chunk01.flatMap nodeEdges = p3EdgeChunk01 := Eq.refl _
private theorem p3Chunk02_edges_eq : p3Chunk02.flatMap nodeEdges = p3EdgeChunk02 := Eq.refl _
private theorem p3Chunk03_edges_eq : p3Chunk03.flatMap nodeEdges = p3EdgeChunk03 := Eq.refl _
private theorem p3Chunk04_edges_eq : p3Chunk04.flatMap nodeEdges = p3EdgeChunk04 := Eq.refl _
private theorem p3Chunk05_edges_eq : p3Chunk05.flatMap nodeEdges = p3EdgeChunk05 := Eq.refl _
private theorem p3Chunk06_edges_eq : p3Chunk06.flatMap nodeEdges = p3EdgeChunk06 := Eq.refl _
private theorem p3Chunk07_edges_eq : p3Chunk07.flatMap nodeEdges = p3EdgeChunk07 := Eq.refl _
private theorem p3Chunk08_edges_eq : p3Chunk08.flatMap nodeEdges = p3EdgeChunk08 := Eq.refl _
private theorem p3Chunk09_edges_eq : p3Chunk09.flatMap nodeEdges = p3EdgeChunk09 := Eq.refl _
private theorem p3Chunk10_edges_eq : p3Chunk10.flatMap nodeEdges = p3EdgeChunk10 := Eq.refl _
private theorem p3Chunk11_edges_eq : p3Chunk11.flatMap nodeEdges = p3EdgeChunk11 := Eq.refl _
private theorem p3Chunk12_edges_eq : p3Chunk12.flatMap nodeEdges = p3EdgeChunk12 := Eq.refl _
private theorem p3Chunk13_edges_eq : p3Chunk13.flatMap nodeEdges = p3EdgeChunk13 := Eq.refl _
private theorem p3Chunk14_edges_eq : p3Chunk14.flatMap nodeEdges = p3EdgeChunk14 := Eq.refl _
private theorem p3Chunk15_edges_eq : p3Chunk15.flatMap nodeEdges = p3EdgeChunk15 := Eq.refl _
private theorem p3Chunk16_edges_eq : p3Chunk16.flatMap nodeEdges = p3EdgeChunk16 := Eq.refl _
private theorem p3Chunk17_edges_eq : p3Chunk17.flatMap nodeEdges = p3EdgeChunk17 := Eq.refl _

private theorem p3_edges_parity : p3CitationEdges = p3Nodes.flatMap nodeEdges := by
  rw [p3CitationEdges, p3EdgeChunks, p3Nodes, flatMap_flatten, p3Chunks]
  simp only [List.map_cons, List.map_nil, p3Chunk00_edges_eq, p3Chunk01_edges_eq, p3Chunk02_edges_eq, p3Chunk03_edges_eq, p3Chunk04_edges_eq, p3Chunk05_edges_eq, p3Chunk06_edges_eq, p3Chunk07_edges_eq, p3Chunk08_edges_eq, p3Chunk09_edges_eq, p3Chunk10_edges_eq, p3Chunk11_edges_eq, p3Chunk12_edges_eq, p3Chunk13_edges_eq, p3Chunk14_edges_eq, p3Chunk15_edges_eq, p3Chunk16_edges_eq, p3Chunk17_edges_eq]

private theorem p4Chunk00_edges_eq : p4Chunk00.flatMap nodeEdges = p4EdgeChunk00 := Eq.refl _
private theorem p4Chunk01_edges_eq : p4Chunk01.flatMap nodeEdges = p4EdgeChunk01 := Eq.refl _
private theorem p4Chunk02_edges_eq : p4Chunk02.flatMap nodeEdges = p4EdgeChunk02 := Eq.refl _
private theorem p4Chunk03_edges_eq : p4Chunk03.flatMap nodeEdges = p4EdgeChunk03 := Eq.refl _
private theorem p4Chunk04_edges_eq : p4Chunk04.flatMap nodeEdges = p4EdgeChunk04 := Eq.refl _
private theorem p4Chunk05_edges_eq : p4Chunk05.flatMap nodeEdges = p4EdgeChunk05 := Eq.refl _
private theorem p4Chunk06_edges_eq : p4Chunk06.flatMap nodeEdges = p4EdgeChunk06 := Eq.refl _

private theorem p4_edges_parity : p4CitationEdges = p4Nodes.flatMap nodeEdges := by
  rw [p4CitationEdges, p4EdgeChunks, p4Nodes, flatMap_flatten, p4Chunks]
  simp only [List.map_cons, List.map_nil, p4Chunk00_edges_eq, p4Chunk01_edges_eq, p4Chunk02_edges_eq, p4Chunk03_edges_eq, p4Chunk04_edges_eq, p4Chunk05_edges_eq, p4Chunk06_edges_eq]

theorem allCitationEdges_parity :
    allCitationEdges = allParagraphNodes.flatMap nodeEdges := by
  rw [allCitationEdges, allCitationChunks, allParagraphNodes, flatMap_flatten, allParagraphChunks]
  simp only [List.map_cons, List.map_nil,
    p1_edges_parity, p2_edges_parity, p3_edges_parity, p4_edges_parity]

end FormalCCC.Structure
