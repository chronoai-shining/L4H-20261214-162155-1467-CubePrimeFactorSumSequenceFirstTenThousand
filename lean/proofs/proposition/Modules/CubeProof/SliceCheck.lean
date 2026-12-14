import CubeProof.SliceStates

namespace CubeProof

def sliceState (index : ℕ) : State := sliceStates[index]!

def sliceStart (index : ℕ) : ℕ :=
  if index = 0 then 1 else 100 * index

def sliceSize (index : ℕ) : ℕ :=
  if index = 0 then 99 else 100

noncomputable def sliceRows (index : ℕ) : List ℕ :=
  (greedyCubeArchivedRows.drop (sliceStart index)).take (sliceSize index)

def sliceCorrect (index : ℕ) : Prop :=
  checkRows (sliceState index) (sliceRows index) = true ∧
    (sliceRows index).foldl advance (sliceState index) = sliceState (index + 1)

noncomputable instance (index : ℕ) : Decidable (sliceCorrect index) := by
  unfold sliceCorrect
  infer_instance

end CubeProof
