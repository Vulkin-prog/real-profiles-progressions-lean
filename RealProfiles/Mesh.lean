module

public import RealProfiles.Layers

/-! # A telescoping proof of quadratic growth without differentiating the distribution -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


variable {F : ℝ → ℝ} {s t h : ℝ}

theorem mesh_step (hs : 0 < s) (hh : 0 ≤ h)
    (H : ∀ v, s ≤ v → v < t → ∀ w, v ≤ w → w ≤ t → (2*w-v)*F v ≤ v * F w)
    (n : ℕ) (hn : s+n*h ≤ t) :
    (s+n*h)*(s+n*h+h) * F s ≤ s*(s+h) * F (s+n*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul (n:ℝ) 1 h, one_mul, ← add_assoc s] at hn ⊢
    rcases hh.eq_or_lt with h₀|h₀
    · simp [← h₀]
    let v := s+n*h
    have h₁ : s ≤ v := le_add_of_nonneg_right (by positivity)
    have h₂ : v < t := lt_of_lt_of_le (lt_add_of_pos_right _ h₀) hn
    have hw := H _ h₁ h₂ _ (le_add_of_nonneg_right h₀.le) hn
    apply le_of_mul_le_mul_left _ (hs.trans_le h₁)
    unfold v at *
    linear_combination (s+n*h+2*h) * ih h₂.le + s*(s+h) * hw

/-- A linear lower support of slope 2F(v)/v suffices. The right endpoint
itself never needs to have such a support. -/
theorem quadratic_growth (hs : 0 ≤ s) (ht : s ≤ t)
    (H : ∀ v, s ≤ v → v < t → ∀ w, v ≤ w → w ≤ t → (2*w-v)*F v ≤ v * F w) :
    t^2 * F s ≤ s^2 * F t := by
  rcases ht.eq_or_lt with rfl|hst
  · exact le_rfl
  rcases hs.eq_or_lt with rfl|h₀
  · have h := H 0 le_rfl hst t hst.le le_rfl
    nlinarith
  have hz : Tendsto (fun n : ℕ => (t-s)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ((hz.const_add t).const_mul t).mul_const (F s)
  have hr := ((hz.const_add s).const_mul s).mul_const (F t)
  simp only [add_zero, ← pow_two] at hl hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : s+n*((t-s)/(n:ℝ)) = t := by field_simp; ring
  simpa only [e] using mesh_step h₀ (div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg n)) H n e.le

end
end RealProfiles
end
