module

public import RealProfiles.Layers

/-! # Integration of powers of the positive part -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem truncated_power {d : ℝ} {n : ℕ} (hn : n ≠ 0) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (∫ v in (0:ℝ)..t, max (v-d) 0 ^ n) = max (t-d) 0 ^ (n+1) / (n+1:ℝ) := by
  have h0 (s : ℝ) (hs : 0 ≤ s) (hsd : s ≤ d) : (∫ v in (0:ℝ)..s, max (v-d) 0 ^ n) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=0) (b:=s) (μ:=volume) (E:=ℝ))
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs]
    intro v hv
    simp [max_eq_right (sub_nonpos.mpr (hv.2.trans hsd)), zero_pow hn]
  rcases le_total t d with h|h
  · simp [h0 t ht h, max_eq_right (sub_nonpos.mpr h)]
  have hc : Continuous (fun v => max (v-d) 0 ^ n) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d t), h0 d hd le_rfl, zero_add,
    max_eq_left (sub_nonneg.mpr h)]
  trans ∫ v in d..t, (v-d)^n
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h]
    intro v hv
    simp [max_eq_left (sub_nonneg.mpr hv.1)]
  rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ => v^n), integral_pow]
  simp

theorem cap_integral (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) {n : ℕ} (hn : n ≠ 0)
    (ht : 0 ≤ t) :
    (∫ v in (0:ℝ)..t, cap μ D n v) = cap μ D (n+1) t / (n+1:ℝ) := by
  have hi : Integrable (fun p : ℝ × K => max (p.1-D p.2) 0 ^ n)
      ((volume.restrict (Set.Ioc 0 t)).prod μ) := by
    apply Integrable.of_bound (by fun_prop) (t^n)
    have ha : ∀ᵐ p : ℝ × K ∂(volume.restrict (Set.Ioc 0 t)).prod μ, p.1 ∈ Set.Ioc 0 t :=
      measurePreserving_fst.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((sub_le_self _ (hd p.2)).trans hp.2) ht) _
  unfold cap
  rw [intervalIntegral.integral_of_le ht, integral_integral_swap hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [← intervalIntegral.integral_of_le ht]
  exact truncated_power hn (hd x) ht

end
end RealProfiles
end
