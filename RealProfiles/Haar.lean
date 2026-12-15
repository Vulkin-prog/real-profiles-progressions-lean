module

/- Adapted from horizontal-progression-models-lean, HorizontalModels/Haar.lean, by Brice Pouly.
   Apache-2.0, commit dab4d31630439f6c668036111dc34989953dde2e. See docs/reuse.json. -/

public import RealProfiles.Model

/-! # Independence of two sites and transfer of null sets -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace RealProfiles
public section

section
variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F] {m : Measure E} {ν : Measure F}
  {a b : E → ℝ}

theorem transport {f : E → F} (h : MeasurePreserving f m ν)
    {g : F → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂m = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

theorem profile.int [IsFiniteMeasure m] (h : profile a) : Integrable a m :=
  Integrable.of_bound h.1.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa using h.2 x)

theorem profile.mul (ha : profile a) (hb : profile b) : profile (fun x => a x*b x) := by
  refine ⟨ha.1.mul hb.1,fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha.2 x)).trans (hb.2 x)

theorem profile.absval (ha : profile a) : profile (fun x => |a x|) :=
  ⟨by simpa only [Real.norm_eq_abs] using ha.1.norm,fun x => by simpa using ha.2 x⟩

theorem profile.sq (ha : profile a) : profile (fun x => a x^2) := by
  simpa only [pow_two] using ha.mul ha

theorem profile.comp {g : F → E} (ha : profile a) (hg : Measurable g) :
    profile (fun x => a (g x)) := ⟨ha.1.comp hg,fun _ => ha.2 _⟩

theorem profile.range [IsProbabilityMeasure m] (ha : profile a) : |∫ x, a x ∂m|≤1 := by
  apply le_trans (abs_integral_le_integral_abs)
  simpa using integral_mono (μ:=m) ha.int.abs (integrable_const 1) (fun x => ha.2 x)

end

variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
variable {a b : K → ℝ} {q r : K}

omit [CompactSpace K] in
theorem site_measurable (i : ℤ) : Measurable (site (K:=K) i) := by
  unfold site
  exact (continuous_fst.add (continuous_snd.zsmul i)).measurable

theorem site_pair (i j : ℤ) (hs : Function.Surjective fun z : K => (j-i) • z) :
    MeasurePreserving (fun z : K × K => (site i z,site j z)) (μ.prod μ) (μ.prod μ) := by
  let f : K × K →+ K × K :=
    { toFun := fun z => (site i z,site j z)
      map_zero' := by simp [site]
      map_add' := by
        intro z w
        ext <;> simp only [site,Prod.fst_add,Prod.snd_add,smul_add] <;> abel }
  apply AddMonoidHom.measurePreserving (f:=f)
  · change Continuous (fun z : K × K => (z.1+i • z.2,z.1+j • z.2))
    fun_prop
  · rintro ⟨x,y⟩
    obtain ⟨z,hz⟩ := hs (y-x)
    dsimp at hz
    rw [sub_smul] at hz
    refine ⟨(x-i • z,z),?_⟩
    change (x-i • z+i • z,x-i • z+j • z)=(x,y)
    ext <;> simp only [sub_add_cancel]
    rw [show x-i • z+j • z=x+(j • z-i • z) by abel,hz]
    abel
  simp

theorem site_preserving (i : ℤ) :
    MeasurePreserving (site i) (μ.prod μ) μ := by
  have ht := site_pair (μ:=μ) i (i+1) (by intro y; exact ⟨y,by simp⟩)
  exact measurePreserving_fst.comp ht

theorem site_ae (i : ℤ) {P : K → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂μ.prod μ, P (site i z) :=
  (site_preserving i).quasiMeasurePreserving.ae hp

omit [CompactSpace K] [SecondCountableTopology K] [IsProbabilityMeasure μ] in
theorem centered (ha : anti μ q a) : ∫ t, a t ∂μ = 0 := by
  have h : ∫ t, a (t+q) ∂μ = ∫ t, -a t ∂μ := integral_congr_ae ha
  rw [integral_add_right_eq_self,integral_neg] at h
  linarith

omit [CompactSpace K] in
theorem profile.shift (ha : profile a) (r : K) : profile (fun x => a (x+r)) :=
  ha.comp (measurable_id.add measurable_const)

omit [CompactSpace K] in
theorem profile.folded (ha : profile a) (r : K) : profile (fold r a) :=
  ha.mul (ha.shift r)

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] in
theorem anti.step (ha : anti μ q a) (hr : r+r=q) : anti μ r (fold r a) := by
  filter_upwards [ha] with t ht
  simp only [fold,add_assoc,hr,ht]
  ring

variable [DivisibleBy K ℤ]

theorem two_sites {i j : ℤ} (h : i≠j) (ha : Measurable a) (hb : Measurable b) :
    ∫ z, a (site i z)*b (site j z) ∂μ.prod μ = (∫ x, a x ∂μ)*(∫ x, b x ∂μ) := by
  have ht := site_pair (μ:=μ) i j (fun y => ⟨_,DivisibleBy.div_cancel y (sub_ne_zero.mpr h.symm)⟩)
  rw [← integral_prod_mul]
  exact transport ht ((ha.comp measurable_fst).mul (hb.comp measurable_snd))

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem halve (q : K) : ∃ r : K, r+r=q := by
  refine ⟨DivisibleBy.div q (2:ℤ),?_⟩
  simpa only [two_zsmul] using DivisibleBy.div_cancel q (by decide : (2:ℤ)≠0)

end
end RealProfiles
end
