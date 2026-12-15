module

public import RealProfiles.Slope
public import RealProfiles.CapIntegral

/-! # Upper tails on every scale and for every positive integral power -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
omit [IsProbabilityMeasure μ] in
theorem cap_empty (hd : ∀ x, v ≤ D x) {n : ℕ} (hn : n ≠ 0) : cap μ D n v = 0 := by
  have he (x : K) : max (v-D x) 0 = 0 := max_eq_right (sub_nonpos.mpr (hd x))
  simp [cap, he, zero_pow hn]

theorem cap_rescale (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    {n : ℕ} (hn : n ≠ 0) (hv : 0 ≤ v) (hs : 0 < s) :
    cap μ D (n+1) (s*v) / (n+1:ℝ) =
      s * ∫ u in (0:ℝ)..v, cap μ D n (s*u) := by
  rw [intervalIntegral.integral_comp_mul_left _ hs.ne', mul_zero, smul_eq_mul,
    mul_inv_cancel_left₀ hs.ne', cap_integral hm hd hn (mul_nonneg hs.le hv)]

/-- A quadratic bound on the first cap propagates with a gain of one
power at each integration. -/
theorem cap_scale (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 t) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D n (s*v) ≤ s^(n+1) * cap μ D n v := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h, zero_mul, cap_empty hd (by omega), zero_pow (by omega), zero_mul]
  induction n, hn using Nat.le_induction generalizing v with
  | base =>
    rcases hv.1.eq_or_lt with h₀|h₀
    · rw [← h₀, mul_zero, cap_empty hd one_ne_zero, mul_zero]
    have r := first_cap (μ:=μ) hm hd (t:=v)
      (fun u hu hut => H u hu (hut.trans_le hv.2))
      (mul_nonneg h.le h₀.le) (mul_le_of_le_one_left h₀.le hs.2)
    apply le_of_mul_le_mul_left _ (pow_pos h₀ 2)
    rw [mul_pow] at r
    exact r.trans_eq (by ring)
  | succ n hn ih =>
    have hq : Monotone (fun u => cap μ D n (s*u)) :=
      (cap_mono hm hd n).comp (monotone_id.const_mul h.le)
    have h₁ : IntervalIntegrable (fun u => cap μ D n (s*u)) volume 0 v :=
      hq.intervalIntegrable
    have h₂ : IntervalIntegrable (cap μ D n) volume 0 v := (cap_mono hm hd n).intervalIntegrable
    have hr := intervalIntegral.integral_mono_on hv.1 h₁ (h₂.const_mul (s^(n+1)))
      (fun u hu => ih ⟨hu.1, hu.2.trans hv.2⟩)
    apply (div_le_div_iff_of_pos_right (show (0:ℝ) < n+1 by positivity)).mp
    rw [cap_rescale hm hd (by omega) hv.1 h]
    rw [intervalIntegral.integral_const_mul, cap_integral hm hd (by omega) hv.1] at hr
    exact (mul_le_mul_of_nonneg_left hr h.le).trans_eq (by ring)

end
end RealProfiles
end
