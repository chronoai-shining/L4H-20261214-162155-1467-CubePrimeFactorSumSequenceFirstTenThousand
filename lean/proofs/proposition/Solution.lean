import Target
import CubeProof.PrimeCertificate
import CubeProof.RowCertificate

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨CubeProof.archive_length, ?_⟩
  intro a ha i
  by_cases hi : i.val = 0
  · rw [hi, ha.1]
    rfl
  · let k := i.val - 1
    have hk : k < (greedyCubeArchivedRows.drop 1).length := by
      rw [List.length_drop, CubeProof.archive_length]
      have hlt := i.isLt
      unfold k
      omega
    have h := CubeProof.checkRows_correct CubeProof.primeMask_correct a ha 0 (3,1)
      (greedyCubeArchivedRows.drop 1) (CubeProof.starts a ha) CubeProof.archive_checked k hk
    have he : 0 + 1 + k = i.val := by unfold k; omega
    rw [he] at h
    rw [h]
    have hindex : i.val < greedyCubeArchivedRows.length := by
      rw [CubeProof.archive_length]
      exact i.isLt
    simp only [List.getElem_drop, show 1 + k = i.val by omega,
      List.getElem?_eq_getElem hindex, Option.getD_some]
