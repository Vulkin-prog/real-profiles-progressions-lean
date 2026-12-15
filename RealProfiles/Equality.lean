module

public import RealProfiles.FourTimes

/-! # A forty-sector witness for the optimal constant eight -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- A step sign on forty cyclic sectors. -/
def witness (n : ℕ) : ℤ :=
  if n%40 ∈ ({8,12,14,15,17,20,22,23,24,26,27,30,31,36,37,38,39} : Finset ℕ) then -1 else 1

/-- S is the half-circle sign at double frequency. Rotation by four sectors
has two errors, zero lag-two sum and lag-four sum eight. -/
theorem witness_sums :
    (∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|) = 4 ∧
    (∑ i ∈ range 40, witness i*witness (i+8)) = 0 ∧
    (∑ i ∈ range 40, witness i*witness (i+16)) = 8 := by
  norm_num [sum_range_succ,witness]

/-- Sharpness of the coefficient on the discrete model. -/
theorem witness_exact :
    let d : ℝ := (↑(∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|))/40
    let m : ℕ → ℝ := fun k => (↑(∑ i ∈ range 40, witness i*witness (i+k)))/40
    0 < d ∧ 8*d = 1-4*|m 8|-|m 16| := by
  dsimp only
  rw [witness_sums.1,witness_sums.2.1,witness_sums.2.2]
  norm_num

end
end RealProfiles
end
