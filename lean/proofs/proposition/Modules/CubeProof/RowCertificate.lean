import CubeProof.SliceCheck0
import CubeProof.SliceCheck1
import CubeProof.SliceCheck2
import CubeProof.SliceCheck3
import CubeProof.SliceCheck4

namespace CubeProof

theorem verifiedSlice (b : Fin 100) : sliceCorrect b.val := by
  fin_cases b
  · exact verifiedSlice0
  · exact verifiedSlice1
  · exact verifiedSlice2
  · exact verifiedSlice3
  · exact verifiedSlice4
  · exact verifiedSlice5
  · exact verifiedSlice6
  · exact verifiedSlice7
  · exact verifiedSlice8
  · exact verifiedSlice9
  · exact verifiedSlice10
  · exact verifiedSlice11
  · exact verifiedSlice12
  · exact verifiedSlice13
  · exact verifiedSlice14
  · exact verifiedSlice15
  · exact verifiedSlice16
  · exact verifiedSlice17
  · exact verifiedSlice18
  · exact verifiedSlice19
  · exact verifiedSlice20
  · exact verifiedSlice21
  · exact verifiedSlice22
  · exact verifiedSlice23
  · exact verifiedSlice24
  · exact verifiedSlice25
  · exact verifiedSlice26
  · exact verifiedSlice27
  · exact verifiedSlice28
  · exact verifiedSlice29
  · exact verifiedSlice30
  · exact verifiedSlice31
  · exact verifiedSlice32
  · exact verifiedSlice33
  · exact verifiedSlice34
  · exact verifiedSlice35
  · exact verifiedSlice36
  · exact verifiedSlice37
  · exact verifiedSlice38
  · exact verifiedSlice39
  · exact verifiedSlice40
  · exact verifiedSlice41
  · exact verifiedSlice42
  · exact verifiedSlice43
  · exact verifiedSlice44
  · exact verifiedSlice45
  · exact verifiedSlice46
  · exact verifiedSlice47
  · exact verifiedSlice48
  · exact verifiedSlice49
  · exact verifiedSlice50
  · exact verifiedSlice51
  · exact verifiedSlice52
  · exact verifiedSlice53
  · exact verifiedSlice54
  · exact verifiedSlice55
  · exact verifiedSlice56
  · exact verifiedSlice57
  · exact verifiedSlice58
  · exact verifiedSlice59
  · exact verifiedSlice60
  · exact verifiedSlice61
  · exact verifiedSlice62
  · exact verifiedSlice63
  · exact verifiedSlice64
  · exact verifiedSlice65
  · exact verifiedSlice66
  · exact verifiedSlice67
  · exact verifiedSlice68
  · exact verifiedSlice69
  · exact verifiedSlice70
  · exact verifiedSlice71
  · exact verifiedSlice72
  · exact verifiedSlice73
  · exact verifiedSlice74
  · exact verifiedSlice75
  · exact verifiedSlice76
  · exact verifiedSlice77
  · exact verifiedSlice78
  · exact verifiedSlice79
  · exact verifiedSlice80
  · exact verifiedSlice81
  · exact verifiedSlice82
  · exact verifiedSlice83
  · exact verifiedSlice84
  · exact verifiedSlice85
  · exact verifiedSlice86
  · exact verifiedSlice87
  · exact verifiedSlice88
  · exact verifiedSlice89
  · exact verifiedSlice90
  · exact verifiedSlice91
  · exact verifiedSlice92
  · exact verifiedSlice93
  · exact verifiedSlice94
  · exact verifiedSlice95
  · exact verifiedSlice96
  · exact verifiedSlice97
  · exact verifiedSlice98
  · exact verifiedSlice99

theorem archive_length : greedyCubeArchivedRows.length = 10000 := by decide +kernel

private theorem sliceStart_next (i : ℕ) : sliceStart i + sliceSize i = sliceStart (i + 1) := by
  cases i with
  | zero => decide
  | succ i =>
    simp only [sliceStart, sliceSize, Nat.succ_ne_zero, ite_false]
    omega

private theorem validate_suffix (i : ℕ) (hi : i < 100)
    (htail : checkRows (sliceState (i + 1))
        (greedyCubeArchivedRows.drop (sliceStart (i + 1))) = true) :
    checkRows (sliceState i) (greedyCubeArchivedRows.drop (sliceStart i)) = true := by
  have hslice : sliceCorrect i := verifiedSlice ⟨i,hi⟩
  have hsplit : sliceRows i ++ greedyCubeArchivedRows.drop (sliceStart (i + 1)) =
      greedyCubeArchivedRows.drop (sliceStart i) := by
    rw [sliceRows, ← sliceStart_next, ← List.drop_drop, List.take_append_drop]
  rw [← hsplit, checkRows_append, hslice.1, hslice.2, htail]
  rfl

private theorem suffix_checked (remaining : ℕ) (h : remaining ≤ 100) :
    checkRows (sliceState (100 - remaining))
      (greedyCubeArchivedRows.drop (sliceStart (100 - remaining))) = true := by
  induction remaining with
  | zero =>
    have hstart : sliceStart (100 - 0) = 10000 := by decide
    rw [hstart, ← archive_length, List.drop_length]
    rfl
  | succ remaining ih =>
    apply validate_suffix _ (by omega)
    have he : 100 - (remaining + 1) + 1 = 100 - remaining := by omega
    rw [he]
    exact ih (by omega)

theorem archive_checked : checkRows (3,1) (greedyCubeArchivedRows.drop 1) = true :=
  suffix_checked 100 le_rfl

end CubeProof
