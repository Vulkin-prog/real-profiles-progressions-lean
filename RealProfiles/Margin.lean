module

public import RealProfiles.Design

/-! # Sharp Walsh certificate after the finite inequality is transferred -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
theorem removed_range (hm : Odd m) (hr : m ≤ r) :
    0 < removed r m ∧ removed r m < 1 := by
  have h₂ : (2:ℝ) ≤ 2^m := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm.pos)
  have ht : 0 < r := hm.pos.trans_le hr
  have hv : |(-1/4:ℝ)^r| < (3/8:ℝ)^r := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ (by norm_num) (abs_nonneg _) ht.ne'
  have hw : (3/8:ℝ)^r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) ht.ne'
  have hx := abs_lt.mp hv
  unfold removed
  constructor
  · apply div_pos _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (3/8:ℝ)^r)]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left hw (by positivity : 0 < (2:ℝ)^m)]

/-- Dimension-sensitive improvement of Theorem 9.3, conditional on the
averaged finite tests. Here u is the mean and v is the second moment.
The two functional values state the total mass and the constant coefficient. -/
theorem margin (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    {d u v : ℝ} (hv : u^2 ≤ v) (hd : 0 ≤ d)
    (hs : ∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ L (shiftType i j))
    (h₀ : L (fun _ => 1) = d-7/300+2/15*v)
    (h₁ : L (fun y => baseShift y^r) = d-7/300+2/15*u^2) :
    max 0 (7/300 - 2/15*u^2 + 2/15*(v-u^2)*removed r m/(1-removed r m)) ≤ d ∧
    max 0 ((9-64*u^2)/500) ≤ d := by
  have H := design (L:=L) hm hr ht
    (fun k hk hx => hs k k (by omega) (by omega))
    (fun k hk hx => hs (k+1) k (by omega) (by omega))
    (hs m 0 (by simpa using hm.pos) (by simpa using hr))
  rw [h₀,h₁] at H
  have ha := removed_range hm hr
  have hn := sub_pos.mpr ha.2
  have hq : 7/300 - 2/15*u^2 + 2/15*(v-u^2)*removed r m/(1-removed r m) ≤ d := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith
  refine ⟨max_le hd hq,max_le hd ?_⟩
  have hp : 0 ≤ 2/15*(v-u^2)*removed r m/(1-removed r m) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hv)) ha.1.le) hn.le
  by_cases hx : u^2 ≤ 1
  · linarith
  · linarith

end
end RealProfiles
end
