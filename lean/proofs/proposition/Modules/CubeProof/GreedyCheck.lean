import CubeProof.PrimeCertificate

namespace CubeProof

def available (used previous : ℕ) : ℕ :=
  (primeMask >>> previous) &&& ((2 ^ 20608 - 1) ^^^ used)

def accepts (used previous value : ℕ) : Bool :=
  decide (0 < value ∧ previous + value < 20608) &&
    (available used previous).testBit value &&
    decide (available used previous &&& (2 ^ value - 1) = 0)

abbrev State := ℕ × ℕ

def advance (state : State) (value : ℕ) : State :=
  (state.1 ||| 2 ^ value, value)

def checkRows (state : State) : List ℕ → Bool
  | [] => true
  | value :: rows => accepts state.1 state.2 value && checkRows (advance state value) rows

theorem checkRows_append (state : State) (first second : List ℕ) :
    checkRows state (first ++ second) =
      (checkRows state first && checkRows (first.foldl advance state) second) := by
  induction first generalizing state with
  | nil => simp [checkRows]
  | cons value rest ih =>
    simp only [List.cons_append, checkRows, List.foldl_cons, ih, Bool.and_assoc]

abbrev PrimeMaskSound : Prop :=
  ∀ n : ℕ, n < 20608 →
    (primeMask.testBit n = true ↔ greedyCubeProperty (greedyDistinctPrimeSum n))

def describesPrefix (a : ℕ → ℕ) (n : ℕ) (state : State) : Prop :=
  state.2 = a n ∧ ∀ v, state.1.testBit v = true ↔ v = 0 ∨ ∃ j ≤ n, a j = v

private theorem available_at (hsound : PrimeMaskSound) {used previous v : ℕ}
    (hbound : previous + v < 20608) :
    (available used previous).testBit v = true ↔
      greedyCubeProperty (greedyDistinctPrimeSum (previous + v)) ∧ used.testBit v = false := by
  have hv : v < 20608 := by omega
  simp only [available, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, hv, decide_true, Bool.and_eq_true]
  rw [hsound _ hbound]
  cases used.testBit v <;> simp

private theorem leastEligible (hsound : PrimeMaskSound) (a : ℕ → ℕ)
    (n : ℕ) (state : State) (value : ℕ) (hstate : describesPrefix a n state)
    (hcheck : accepts state.1 state.2 value = true) :
    IsLeast
      {v | 0 < v ∧ (∀ j ≤ n, a j ≠ v) ∧ greedyCubeProperty (greedyDistinctPrimeSum (a n + v))}
      value := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hpos, hbound⟩, hbit⟩, hlow⟩ := hcheck
  obtain ⟨hcube, hnew⟩ := (available_at hsound hbound).mp hbit
  constructor
  · refine ⟨hpos, ?_, hstate.1 ▸ hcube⟩
    intro j hj hval
    have hused := (hstate.2 value).mpr (Or.inr ⟨j,hj,hval⟩)
    exact Bool.noConfusion (hnew.symm.trans hused)
  · intro v hv
    change 0 < v ∧ (∀ j ≤ n, a j ≠ v) ∧
      greedyCubeProperty (greedyDistinctPrimeSum (a n + v)) at hv
    by_contra! hlt
    have hvbound : state.2 + v < 20608 := by omega
    have hnbit : state.1.testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      rcases (hstate.2 v).mp ht with hzero | ⟨j,hj,heq⟩
      · omega
      · exact hv.2.1 j hj heq
    have ha := (available_at hsound hvbound).mpr ⟨hstate.1.symm ▸ hv.2.2, hnbit⟩
    have hz := congrArg (fun b : ℕ => b.testBit v) hlow
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, ha, hlt, decide_true,
      Bool.and_self, Nat.zero_testBit] at hz
    exact Bool.noConfusion hz

theorem accepts_correct (hsound : PrimeMaskSound) (a : ℕ → ℕ) (ha : greedyCubeRule a)
    (n : ℕ) (state : State) (value : ℕ) (hstate : describesPrefix a n state)
    (hcheck : accepts state.1 state.2 value = true) :
    a (n + 1) = value ∧ describesPrefix a (n + 1) (advance state value) := by
  have heq := (ha.2 n).unique (leastEligible hsound a n state value hstate hcheck)
  refine ⟨heq, heq.symm, ?_⟩
  intro v
  change (state.1 ||| 2 ^ value).testBit v = true ↔ _
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hstate.2]
  constructor
  · rintro ((hzero | ⟨j,hj,hvalue⟩) | hnew)
    · exact Or.inl hzero
    · exact Or.inr ⟨j, by omega, hvalue⟩
    · exact Or.inr ⟨n+1, le_rfl, heq.trans hnew⟩
  · rintro (hzero | ⟨j,hj,hvalue⟩)
    · exact Or.inl (Or.inl hzero)
    · by_cases hold : j ≤ n
      · exact Or.inl (Or.inr ⟨j,hold,hvalue⟩)
      · have hlast : j = n + 1 := by omega
        exact Or.inr (heq.symm.trans (hlast ▸ hvalue))

theorem checkRows_correct (hsound : PrimeMaskSound) (a : ℕ → ℕ)
    (ha : greedyCubeRule a) (n : ℕ) (state : State) (rows : List ℕ)
    (hstate : describesPrefix a n state) (hcheck : checkRows state rows = true)
    (k : ℕ) (hk : k < rows.length) :
    a (n + 1 + k) = rows[k] := by
  induction rows generalizing n state k with
  | nil => simp at hk
  | cons value rest ih =>
    simp only [checkRows, Bool.and_eq_true] at hcheck
    obtain ⟨hfirst, hrest⟩ := hcheck
    obtain ⟨heq, hnext⟩ := accepts_correct hsound a ha n state value hstate hfirst
    cases k with
    | zero => exact heq
    | succ k =>
      have h := ih (n+1) (advance state value) hnext hrest k (by simpa using hk)
      simpa only [List.getElem_cons_succ, Nat.add_succ, Nat.succ_add] using h

theorem starts (a : ℕ → ℕ) (ha : greedyCubeRule a) : describesPrefix a 0 (3, 1) := by
  refine ⟨ha.1.symm, ?_⟩
  intro v
  change (3 : ℕ).testBit v = true ↔ _
  rw [show (3 : ℕ) = 2 ^ 2 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  simp only [Nat.le_zero, exists_eq_left, ha.1]
  omega

end CubeProof
