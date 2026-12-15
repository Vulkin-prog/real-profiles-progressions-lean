module

public import RealProfiles.Horizontal
public import Mathlib.MeasureTheory.Group.Circle

/-! # The atomless spectral remainder -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
theorem geom_uniform (z : Circle) (N : ℕ) :
    ‖(∑ i ∈ range N, (z:ℂ)^(i+1))/(N:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_natCast]
  rcases N.eq_zero_or_pos with h|h
  · simp [h]
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul]
  exact (norm_sum_le ..).trans (by simp [norm_pow])

theorem geom_decay {z : Circle} (hz : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, (z:ℂ)^(i+1))/(N:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (2/‖(z:ℂ)-1‖)) (fun _ => norm_nonneg _)
  intro N
  simp_rw [pow_succ,← sum_mul,geom_sum_eq (mt Circle.coe_eq_one.mp hz),norm_div,norm_mul,
    Complex.norm_natCast,Circle.norm_coe,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by simp [norm_pow]; norm_num)

theorem negligible {σ : Measure Circle} [IsFiniteMeasure σ] (hs : ∀ z, σ {z} = 0) :
    ∀ᵐ x ∂σ.prod σ, x.1*x.2 ≠ 1 := by
  rw [ae_iff]
  have he : {x : Circle × Circle | ¬ x.1*x.2 ≠ 1} = {x | x.1*x.2 = 1} := by simp
  rw [he,Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have ht (z : Circle) : Prod.mk z ⁻¹' {x : Circle × Circle | x.1*x.2 = 1} = {z⁻¹} := by
    ext x
    simp [mul_eq_one_iff_inv_eq,eq_comm]
  simp only [ht,hs,lintegral_zero]

end
end RealProfiles
end
