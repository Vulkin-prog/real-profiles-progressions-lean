module

public import RealProfiles.Margin

/-! # Nonnegative weights of the dual certificate in ordinary degrees -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
/-- The functional giving the converse has nonnegative Bernstein weights,
so the converse is valid for tests with arbitrary nonnegative level masses. -/
theorem dual_weights (hr : r ≤ m+1) (s : ℕ) (hs : s ≤ r) :
    0 ≤ endpoint m (fun y => (5*(1-y)/8)^s * (baseShift y)^(r-s)) := by
  unfold endpoint
  apply div_nonneg _ (by positivity)
  dsimp only
  rw [show baseShift 0 = 3/8 by norm_num [baseShift],
    show baseShift (-1) = -1/4 by norm_num [baseShift]]
  by_cases ht : s = r
  · subst s
    rw [Nat.sub_self,pow_zero,pow_zero]
    norm_num
    positivity
  let a : ℝ := 5*(1-0)/8
  let b : ℝ := 3/8
  let c : ℝ := 5*(1- -1)/8
  let d : ℝ := 1/4
  change 0 ≤ 2^m*(a^s*b^(r-s)) + c^s*(-1/4:ℝ)^(r-s)
  have hv : c^s*d^(r-s) ≤ 2^m*(a^s*b^(r-s)) := by
    have hd : 0 ≤ d := by norm_num [d]
    have he : 0 ≤ a := by norm_num [a]
    have hf : 0 ≤ b := by norm_num [b]
    rcases Nat.exists_eq_succ_of_ne_zero (show r-s ≠ 0 by omega) with ⟨k,hk⟩
    have h₁ : c^s = 2^s*a^s := by rw [← mul_pow];norm_num [c,a]
    have h₂ : d^(k+1) ≤ (2:ℝ)^k*b^(k+1) := by
      rw [pow_succ,pow_succ,← mul_assoc,← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hd (by norm_num [b,d]) k)
        (by norm_num [b,d]) hd (by positivity)
    rw [h₁,hk]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^s*a^s)).trans ?_
    calc
      _ = 2^(s+k)*(a^s*b^(k+1)) := by rw [pow_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hl : |c^s*(-1/4:ℝ)^(r-s)| = c^s*d^(r-s) := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num [c] : 0 ≤ c) s),abs_pow]
    norm_num [d]
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp (abs_le.mp (hl.le.trans hv)).1

end
end RealProfiles
end
