import Target

namespace CubeProof

def primeSum (n : ℕ) : ℕ := n.primeFactorsList.dedup.sum

theorem primeSum_correct (n : ℕ) : primeSum n = greedyDistinctPrimeSum n := by
  unfold primeSum greedyDistinctPrimeSum
  rw [← Nat.toFinset_factors, ← List.toFinset_dedup]
  simpa using (List.sum_toFinset id (List.nodup_dedup n.primeFactorsList)).symm

def cubeSmall (n : ℕ) : Bool := (List.range 28).any fun k => k ^ 3 == n

theorem cubeSmall_correct {n : ℕ} (h : n < 28 ^ 3) :
    cubeSmall n = true ↔ greedyCubeProperty n := by
  simp only [cubeSmall, List.any_eq_true, List.mem_range, beq_iff_eq, greedyCubeProperty]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    by_contra! hk
    exact (not_le_of_gt h) (Nat.pow_le_pow_left hk 3)

end CubeProof
