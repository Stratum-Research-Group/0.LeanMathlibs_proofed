import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersTrdeg
import Desingularization.SemistableReduction.ChartsOfValuations.AlgebraicResidueExtension
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isLocalRing_centerSubalgebra {S : Subalgebra k Ω} (hS : ∀ f ∈ S, w f ≤ 1) : IsLocalRing (localizationAtCenterSubalgebra w S) :=
  RegularChartDimension.isLocalRing_of_le_one_of_inv_mem _ (valuation_le_one_of_mem_localizationAtCenterSubalgebra hS) (fun _ hf h => inv_mem_localizationAtCenterSubalgebra hf h)

theorem mem_maximalIdeal_centerSubalgebra_iff {S : Subalgebra k Ω} (hS : ∀ f ∈ S, w f ≤ 1) [IsLocalRing (localizationAtCenterSubalgebra w S)] (f : localizationAtCenterSubalgebra w S) :
    f ∈ IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S) ↔ w (f : Ω) < 1 :=
  RegularChartDimension.mem_maximalIdeal_iff_valuation_lt_one _ (valuation_le_one_of_mem_localizationAtCenterSubalgebra hS) (fun _ hf h => inv_mem_localizationAtCenterSubalgebra hf h) f

theorem isLocalization_centerSubalgebra_atPrime {S : Subalgebra k Ω} (hS : ∀ f ∈ S, w f ≤ 1) [IsLocalRing (localizationAtCenterSubalgebra w S)]
    {T : Type*} [CommRing T] [Algebra T (localizationAtCenterSubalgebra w S)]
    (hsurj : ∀ f ∈ S, ∃ t, ((algebraMap T (localizationAtCenterSubalgebra w S) t : localizationAtCenterSubalgebra w S) : Ω) = f)
    (hinj : Function.Injective (algebraMap T (localizationAtCenterSubalgebra w S))) :
    IsLocalization.AtPrime (localizationAtCenterSubalgebra w S)
      ((IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)).comap (algebraMap T (localizationAtCenterSubalgebra w S))) := by
  unfold IsLocalization.AtPrime
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hy' : algebraMap T (localizationAtCenterSubalgebra w S) y ∉ IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S) := hy
    by_contra hu
    exact hy' ((IsLocalRing.mem_maximalIdeal _).2 hu)
  · intro z
    obtain ⟨g, hg, h, hh, h1, hz⟩ := z.2
    obtain ⟨tg, htg⟩ := hsurj g hg
    obtain ⟨th, hth⟩ := hsurj h hh
    have hth' : th ∈ ((IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)).comap
        (algebraMap T (localizationAtCenterSubalgebra w S))).primeCompl := by
      change algebraMap T (localizationAtCenterSubalgebra w S) th ∉ IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)
      rw [mem_maximalIdeal_centerSubalgebra_iff hS, hth, h1]
      exact lt_irrefl _
    refine ⟨(tg, ⟨th, hth'⟩), Subtype.ext ?_⟩
    have h0 : h ≠ 0 := by
      rintro rfl
      simp at h1
    change (z : Ω) * ((algebraMap T (localizationAtCenterSubalgebra w S) th : localizationAtCenterSubalgebra w S) : Ω) =
      ((algebraMap T (localizationAtCenterSubalgebra w S) tg : localizationAtCenterSubalgebra w S) : Ω)
    rw [hth, htg, hz, div_mul_cancel₀ _ h0]
  · intro a b hab
    exact ⟨1, by rw [hinj hab]⟩

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
