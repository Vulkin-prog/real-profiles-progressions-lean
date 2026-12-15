module

public import RealProfiles.Transform

/-! # The sumset estimate on a compact connected abelian group -/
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
variable [PreconnectedSpace K]

variable {A B S : Set K}

theorem iterated_cover (hS : MeasurableSet S)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) (n : ℕ) :
    μ.real A + μ.real B ≤ μ.real S + μ.real S ^ n * μ.real B := by
  induction n generalizing A B with
  | zero =>
    rw [pow_zero, one_mul]
    exact add_le_add_left (covered_mass hS hb h) _
  | succ n ih =>
    obtain ⟨C,D,hC,hD,he,hd,hu⟩ := transform (μ:=μ) hA hB h
    have H := covered_mass hS hb h
    have h1 : μ.real A ≤ 1 :=
      (measureReal_mono (μ:=μ) (Set.subset_univ _)).trans (by simp)
    have hv : 0 < μ.real C := by nlinarith
    have hw : 0 < μ.real D := hd.symm ▸ mul_pos ha hb
    rw [← he, pow_succ, mul_assoc]
    apply (ih hC hD hv hw hu).trans
    gcongr
    rw [hd]
    gcongr

/-- Connected Kneser inequality for positive Borel summands. The cover S
may be any Borel set, avoiding any measurability hypothesis on A+B. -/
theorem kneser_cover (hS : MeasurableSet S) (hs : μ.real S < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    μ.real A + μ.real B ≤ μ.real S := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (measureReal_nonneg (μ:=μ) (s:=S)) hs
  have hu := (ht.mul_const (μ.real B)).const_add (μ.real S)
  simpa only [zero_mul, add_zero] using
    ge_of_tendsto hu (Eventually.of_forall (iterated_cover hS hA hB ha hb h))

end
end RealProfiles
end
