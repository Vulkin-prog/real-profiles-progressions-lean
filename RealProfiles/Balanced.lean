module

public import RealProfiles.TwoRows

/-! # Positive tests after normalization by the endpoint functional -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
theorem pure_last (hm : Odd m) :
    pureRow L m m 0 = -(2*2^m)*L (shiftType m 0) := by
  unfold pureRow
  rw [show (fun y => (2^m*(-y)^m-(1+y)^m)*(prodShift y)^0) =
    (-(2*2^m):ℝ) • shiftType m 0 by
      funext y
      simp only [Pi.smul_apply,smul_eq_mul,shiftType,hm.neg_pow,div_pow,pow_zero,mul_one,one_mul]
      field_simp
      ring, map_smul,smul_eq_mul]

theorem positive_tests (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    (hc : L (fun _ => 1) = 0)
    (hf : ∀ k : ℕ, 0 < k → 2*k ≤ r → 0 ≤ L (shiftType k k))
    (hg : ∀ k : ℕ, 0 < k → 2*k+1 ≤ r → 0 ≤ L (shiftType (k+1) k))
    (hu : 0 ≤ L (shiftType m 0)) :
    0 ≤ L (fun y => baseShift y^r) := by
  have ha (k : ℕ) (hk : 2*k ≤ r) : 0 ≤ baseRow L 0 k := by
    rcases k.eq_zero_or_pos with hx|hx
    · simp [hx,baseRow,hc]
    · simpa only [baseRow,pow_zero,one_mul,balanced_type] using hf k hx hk
  have hb (k : ℕ) (hk : 0 < k) (ht : 2*k+1 ≤ r) : 0 ≤ midRow L k := by
    simpa only [midRow,adjacent_type] using hg k hk ht
  have hp : (2:ℝ) ≤ 2^m := by simpa using
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm.pos)
  suffices 0 ≤ baseRow L r 0 by simpa only [baseRow,pow_zero,mul_one]
  refine final_step (Y:=pureRow L m) (c:=4*(2^m+1)/3) hm.pos hr ht
    ha hb base_first base_rec (by positivity) ?_ ?_ pure_rec ?_
  · intro k hk
    rw [pure_zero]
    exact mul_nonneg (by linarith) (ha k hk)
  · intro k hk
    rw [pure_first,neg_mul]
    linarith [mul_nonneg (show 0 ≤ ((2:ℝ)^m-2)/3 by linarith) (ha k (by omega))]
  · rw [pure_last hm]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) hu

/-- Dual test supported on the two zeros of the balanced shift. -/
def endpointMap (m : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun := endpoint m
  map_add' := by intro f g; simp only [endpoint,Pi.add_apply]; ring
  map_smul' := by intro c f; simp only [endpoint,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem endpoint_one (m : ℕ) : endpointMap m (fun _ => 1) = 1 := by
  change endpoint m (fun _ => 1) = 1
  unfold endpoint
  field_simp

theorem endpoint_base (r m : ℕ) :
    endpointMap m (fun y => baseShift y^r) = removed r m := by
  change endpoint m (fun y => baseShift y^r) = removed r m
  norm_num [endpoint,baseShift,removed]

end
end RealProfiles
end
