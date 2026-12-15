module

public import RealProfiles.LocalSign

/-! # The sharp doubling obstruction on an arbitrary stationary system -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → X} {A B F : X → ℝ}
/-- A pair of adjacent signs with product u occurs in every three consecutive signs. -/
def covers {X : Type} [MeasurableSpace X] (ν : Measure X) (T : X → X) (S : X → ℝ) (u : ℝ) :=
  ∀ᵐ x ∂ν, S x * S (T x) = u ∨ S (T x) * S (T (T x)) = u

theorem integrate_block (ht : MeasurePreserving T ν ν) {D : X → ℝ}
    (ha : profile A) (hb : profile B) (hd : Integrable D ν) (hm : Measurable D) (u : ℝ)
    (h : ∀ᵐ x ∂ν, 1-u*(A x+2*A (T x)+A (T (T x)))-B x ≤
      2*(D x+D (T x)+D (T (T x))+D (T (T (T x))))) :
    1-4*u*(∫ x, A x ∂ν)-(∫ x, B x ∂ν) ≤ 8*∫ x, D x ∂ν := by
  have hu := ht.comp ht
  have hv := ht.comp hu
  have htA := (ha.comp ht.measurable).int (m:=ν)
  have huA := (ha.comp hu.measurable).int (m:=ν)
  have H₁ : Integrable (fun x => A x+2*A (T x)) ν := ha.int.add (htA.const_mul _)
  have H₂ : Integrable (fun x => A x+2*A (T x)+A ((T ∘ T) x)) ν := H₁.add huA
  have H₃ : Integrable (fun x => 1-u*(A x+2*A (T x)+A ((T ∘ T) x))) ν :=
    (integrable_const _).sub (H₂.const_mul _)
  have J₁ : Integrable (fun x => D x+D (T x)) ν :=
    hd.add (ht.integrable_comp_of_integrable hd)
  have hd₂ : Integrable (fun x => D ((T ∘ T) x)) ν := hu.integrable_comp_of_integrable hd
  have hd₃ : Integrable (fun x => D ((T ∘ T ∘ T) x)) ν := hv.integrable_comp_of_integrable hd
  have J₂ : Integrable (fun x => D x+D (T x)+D ((T ∘ T) x)) ν := J₁.add hd₂
  have J₃ : Integrable (fun x => D x+D (T x)+D ((T ∘ T) x)+D ((T ∘ T ∘ T) x)) ν := J₂.add hd₃
  have he := integral_mono_ae (H₃.sub hb.int) (J₃.const_mul 2) h
  have hd₁ : Integrable (fun x => D (T x)) ν := ht.integrable_comp_of_integrable hd
  rw [integral_sub' H₃ hb.int, integral_sub (integrable_const _) (H₂.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_add H₁ huA, integral_add ha.int (htA.const_mul _), integral_const_mul,
    integral_add J₂ hd₃, integral_add J₁ hd₂, integral_add hd hd₁, transport ht ha.1,
    transport hu ha.1, transport ht hm, transport hu hm, transport hv hm] at he
  linarith

theorem eight_steps {S : X → ℝ} {u : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hs : profile S) (hu : |u| ≤ 1) (ho : covers ν T S u) :
    1-4*u*lag ν (T ∘ T) F-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, 1-S x*(F x*F (T x)) ∂ν := by
  have hg := hs.mul (hf.paired ht.measurable)
  have hD : Integrable (fun x => 1-S x*(F x*F (T x))) ν := (integrable_const _).sub hg.int
  have hU := ht.comp ht
  apply integrate_block ht (hf.paired hU.measurable) (hf.paired (hU.comp hU).measurable)
    hD (measurable_const.sub hg.1) u
  filter_upwards [ho,ht.quasiMeasurePreserving.ae ho] with x h₀ h₁
  apply local_four (hf.2 x) (hf.2 _) (hf.2 _) (hf.2 _) (hf.2 _)
    (hs.2 _) (hs.2 _) (hs.2 _) (hs.2 _) hu
  exact or_iff_not_imp_left.mpr (fun h => ⟨h₀.resolve_right h,h₁.resolve_left h⟩)

end
end RealProfiles
end
