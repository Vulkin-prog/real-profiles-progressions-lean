module

public import RealProfiles.Cesaro

/-! # An elementary equidistribution proof by translating finite averages -/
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
omit [SecondCountableTopology K] [BorelSpace K] in
theorem translate_zero {t : K} (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) (y : K) :
    Tendsto (fun N => av (fun i => f (y+i • t)) N - av (fun i => f (i • t)) N)
      atTop (𝓝 0) := by
  let G : C(K × K,ℝ) := ⟨fun z => f (z.1+z.2),hc.comp (continuous_fst.add continuous_snd)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j,hj⟩ := hd.exists_mem_open
    (Metric.isOpen_ball.preimage G.curry.continuous)
    (show (G.curry ⁻¹' Metric.ball (G.curry y) (ε/2)).Nonempty from
      ⟨y,Metric.mem_ball_self (by positivity)⟩)
  have h₁ (i : ℕ) : |f (y+i • t)-f ((j+i) • t)| ≤ ε/2 := by
    rw [add_smul,← Real.dist_eq,dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (i • t)).trans (Metric.mem_ball.mp hj).le
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (2*(j:ℝ))).eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))
  refine ⟨n,fun N hN => ?_⟩
  rw [Real.dist_eq,sub_zero]
  have h₂ := av_abs (f:=fun i => f (y+i • t)-f ((j+i) • t)) (by positivity : 0 ≤ ε/2) h₁ N
  rw [av_sub] at h₂
  have h₃ := av_displace (f:=fun i => f (i • t)) (fun i => hf.2 _) j N
  refine (abs_sub_le _ (av (fun i => f ((j+i) • t)) N) _).trans_lt ?_
  linarith [show 2*(j:ℝ)/N < ε from (hn N hN).trans_le (by linarith),
    show 2*(j:ℝ)/N < ε/2 from hn N hN]

/-- Dense rotations sample Haar measure on every bounded continuous real test. -/
theorem orbit_mean {t : K} (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) :
    Tendsto (av (fun i => f (i • t))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let A := fun (N : ℕ) (y : K) => av (fun i => f (y+i • t)) N
  let b := av (fun i => f (i • t))
  have hA (N : ℕ) : Measurable (A N) := by unfold A av; have := hf.1; fun_prop
  have h := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n y => A n y-b n) (f:=fun _ => 0) (fun _ => 2)
    (fun n => ((hA n).sub measurable_const).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        rw [show (2:ℝ)=1+1 by norm_num]
        exact add_le_add (av_abs zero_le_one (fun _ => hf.2 _) _)
          (av_abs zero_le_one (fun _ => hf.2 _) _)))
    (Eventually.of_forall (translate_zero hd hc hf))
  simp only [integral_zero] at h
  have hw := (tendsto_const_nhds (x:=(∫ x, f x ∂μ))).sub h
  rw [sub_zero] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hi (i : ℕ) : Integrable (fun y => f (y+(i+1) • t)) μ := (hf.shift _).int
  have hj : Integrable (A N) μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul]
  have hj' : (∫ y, A N y ∂μ) = ∫ y, f y ∂μ := by
    unfold A av
    rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_add_right_eq_self]
    exact av_const _ hn
  rw [hj', sub_sub_cancel]

end
end RealProfiles
end
