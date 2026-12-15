module

public import RealProfiles.Orbit
public import RealProfiles.Distortion

/-! # Wiener mean-square residual and passage to powers -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
variable {f g : K → ℝ}
theorem pow_error {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (p : ℕ) :
    abs (|x|^p - |y|^p) ≤ p*|x-y| := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (abs_sub_le _ (|y|^n*|x|) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_abs,abs_of_nonneg (by positivity : 0 ≤ |y|^n)]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans
        (abs_abs_sub_abs_le_abs_sub _ _))

theorem powers {t : K} [DivisibleBy K ℤ] (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hz : Tendsto (av (fun i => (a i-f (i • t))^2)) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) {p : ℕ} (hp : p ≤ 3) :
    Tendsto (av (fun i => |a (k*i)|^p)) atTop (𝓝 (∫ x, |f x|^p ∂μ)) := by
  let q : K →+ K := {toFun := fun x => k • x
                     map_zero' := smul_zero _
                     map_add' := fun _ _ => smul_add ..}
  have hq : Continuous q := continuous_id.const_smul k
  have hs : Function.Surjective q := by
    intro y
    refine ⟨DivisibleBy.div y (k:ℤ),?_⟩
    change k • DivisibleBy.div y (k:ℤ) = y
    simpa only [natCast_zsmul] using DivisibleBy.div_cancel y (by positivity : (k:ℤ) ≠ 0)
  have hm : MeasurePreserving q μ μ := AddMonoidHom.measurePreserving hq hs rfl
  have hg : profile (fun x => |f x|^p) :=
    ⟨hc.abs.measurable.pow_const _,fun x => by
      rw [abs_of_nonneg (by positivity : 0 ≤ |f x|^p)]
      exact pow_le_one₀ (abs_nonneg _) (hf.2 _)⟩
  rw [← transport hm hg.1]
  refine av_perturb (w:=fun i => (a i-f (i • t))^2) (fun _ => sq_nonneg _) hz hk ?_
    (orbit_mean hd ((hc.abs.pow p).comp hq) (hg.comp hm.measurable))
  intro n
  change (|a (k*n)|^p-|f (k • n • t)|^p)^2 ≤ _
  rw [← mul_smul]
  have h₁ := pow_error (ha (k*n)) (hf.2 ((k*n) • t)) p
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 3 by exact_mod_cast hp)
    (abs_nonneg _))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,mul_pow,sq_abs] at h₃
  norm_num at h₃
  exact h₃

end
end RealProfiles
end
