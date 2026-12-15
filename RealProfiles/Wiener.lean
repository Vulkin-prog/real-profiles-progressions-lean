module

public import RealProfiles.ContinuousSpectrum

/-! # The continuous part of Wiener's lemma for real Fourier coefficients -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {σ : Measure Circle} [IsFiniteMeasure σ]
/-- A finite atomless measure on the circle with real Fourier coefficients
has zero Cesàro mean square. No decay of individual coefficients is required. -/
theorem wiener (hs : ∀ z, σ {z} = 0) {r : ℕ → ℝ}
    (hr : ∀ i, (r i:ℂ) = ∫ z : Circle, (z:ℂ)^i ∂σ) :
    Tendsto (av (fun i => (r i)^2)) atTop (𝓝 0) := by
  let G := fun (i : ℕ) (x : Circle × Circle) => ((x.1*x.2 : Circle):ℂ)^(i+1)
  let S := fun (N : ℕ) (x : Circle × Circle) => (∑ i ∈ range N, G i x)/(N:ℂ)
  have hc (i : ℕ) : Continuous (G i) :=
    ((continuous_fst.mul continuous_snd).subtypeVal).pow _
  have hi (i : ℕ) : Integrable (G i) (σ.prod σ) := (hc i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hA (N : ℕ) : AEStronglyMeasurable (S N) (σ.prod σ) :=
    ((integrable_finsetSum _ fun i _ => hi i).div_const _).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (μ:=σ.prod σ)
    (F:=S) (f:=fun _ => 0) (fun _ => 1) hA (integrable_const _)
    (fun n => Eventually.of_forall fun x => geom_uniform (x.1*x.2) n)
    ((negligible hs).mono fun _ hx => geom_decay hx)
  rw [integral_zero] at h
  have hj (i : ℕ) : (∫ x, G i x ∂σ.prod σ) = ↑((r (i+1))^2) := by
    simp only [G,Circle.coe_mul,mul_pow]
    rw [Complex.ofReal_pow,hr,pow_two]
    exact integral_prod_mul (fun z : Circle => (z:ℂ)^(i+1)) (fun z : Circle => (z:ℂ)^(i+1))
  have hq (N : ℕ) : (∫ x, S N x ∂σ.prod σ) = (av (fun i => (r i)^2) N:ℂ) := by
    unfold S av
    rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
    simp only [hj,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [hq] at h
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h

end
end RealProfiles
end
