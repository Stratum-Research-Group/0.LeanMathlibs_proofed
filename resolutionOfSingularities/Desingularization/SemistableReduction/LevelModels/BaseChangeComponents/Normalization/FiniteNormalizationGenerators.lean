import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.SemistableCharts.NormalizationFiniteness
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitSubmonoid (A₀ A : Subalgebra k K) : Submonoid A₀ where
  carrier := {b | IsUnitIn A (b : K)}
  one_mem' := by
    show Desingularization.LogRegularModels.IsUnitIn A ((1 : A₀) : K)
    rw [OneMemClass.coe_one]
    exact ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  mul_mem' := fun ha hb => Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul ha hb

theorem exists_finite_spanIn_eq_normalization_of_fg (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) {A₀ A : Subalgebra k K} (hle : A₀ ≤ A) (hfg : A₀.FG) (hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A)
    (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c) :
    ∃ T : Set K, T.Finite ∧ (Desingularization.LogRegularModels.normalization A : Set K) = Desingularization.LogRegularModels.spanIn A T := by
  have hfrac₀ : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A₀ := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    obtain ⟨c, hc, d, hd, hdu, hcd⟩ := hloc a ha
    obtain ⟨c', hc', d', hd', hdu', hcd'⟩ := hloc b hb
    refine ⟨c * d', mul_mem hc hd', c' * d, mul_mem hc' hd, ?_, ?_⟩
    · rw [← hcd']; exact mul_ne_zero (mul_ne_zero hb0 hdu'.2.1) hdu.2.1
    · rw [← hcd, ← hcd']; field_simp [hdu.2.1, hdu'.2.1, hb0]
  obtain ⟨-, T, hT, hTeq⟩ := hNF hfg hfrac₀
  refine ⟨T, hT, Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)⟩
  · have hzA : IsIntegral A z := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hz
    letI : Algebra A₀ A := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower A₀ A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsLocalization (unitSubmonoid A₀ A) A :=
      { map_units := fun b => by
          obtain ⟨b, hb⟩ := b
          refine isUnit_iff_exists_inv.2 ⟨⟨(b : K)⁻¹, hb.2.2⟩, Subtype.ext ?_⟩
          exact mul_inv_cancel₀ hb.2.1
        surj := fun a => by
          obtain ⟨c, hc, b, hb, hbu, hab⟩ := hloc a a.2
          exact ⟨⟨⟨c, hc⟩, ⟨⟨b, hb⟩, hbu⟩⟩, Subtype.ext hab⟩
        exists_of_eq := fun {x y} h => ⟨1, by
          simp only [OneMemClass.coe_one, one_mul]
          exact Subtype.ext (show (x : K) = y from congrArg (fun w : A => (w : K)) h)⟩ }
    obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (unitSubmonoid A₀ A) z hzA
    have h1 : (m : K) * z ∈ Desingularization.LogRegularModels.spanIn A₀ T := by
      rw [← hTeq]; exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 hmz
    have h2 : (m : K) * z ∈ Desingularization.LogRegularModels.spanIn A T :=
      Submodule.span_le_restrictScalars A₀ A T h1
    have hz' : z = ((⟨(m : K)⁻¹, hm.2.2⟩ : A) • ((m : K) * z) : K) := by
      show z = (m : K)⁻¹ * ((m : K) * z)
      rw [← mul_assoc, inv_mul_cancel₀ hm.2.1, one_mul]
    rw [hz']
    exact Submodule.smul_mem _ _ h2
  · have hAle : ∀ a ∈ A, a ∈ Desingularization.LogRegularModels.normalization A := fun a ha =>
      Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    refine Submodule.span_induction (p := fun x _ => x ∈ Desingularization.LogRegularModels.normalization A) (fun x hx => ?_) (Desingularization.LogRegularModels.normalization A).zero_mem
      (fun x y _ _ hx hy => (Desingularization.LogRegularModels.normalization A).add_mem hx hy) (fun a x _ hx => ?_) hz
    · have hx₀ : IsIntegral A₀ x := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 (show x ∈ (Desingularization.LogRegularModels.normalization A₀ : Set K) from
        hTeq ▸ Submodule.subset_span hx)
      letI : Algebra A₀ A := (Subalgebra.inclusion hle).toRingHom.toAlgebra
      haveI : IsScalarTower A₀ A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 hx₀.tower_top
    · exact (Desingularization.LogRegularModels.normalization A).mul_mem (hAle a a.2) hx

end Desingularization.SemistableReduction.SemistableCharts.NormalizationFiniteness
