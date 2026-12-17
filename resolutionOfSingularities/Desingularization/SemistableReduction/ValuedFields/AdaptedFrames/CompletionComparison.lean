import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FinitePolynomial
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open scoped NNReal

attribute [local instance] ReductionSetup.nf ReductionSetup.um ReductionSetup.alg ReductionSetup.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  (S : ReductionSetup k K v p)

noncomputable def canonicalElement : K →+* S.comparisonConstant := S.η.toRingHom.codRestrict S.comparisonConstant S.hL

lemma coe_eta (g : K) : ((canonicalElement S g : S.comparisonConstant) : S.P) = S.η g := rfl

lemma baseField_le_completion : S.K'.toSubring ≤ S.comparisonConstant := S.aff.2.2.1

lemma scalar_mem_completion (c : k) : algebraMap k S.P c ∈ S.comparisonConstant := baseField_le_completion S (S.le₁ (S.P₀_k c))

lemma lambda_mem_completion : S.lam ∈ S.comparisonConstant := baseField_le_completion S (S.le₁ S.lam_mem.1)

lemma lambda_mem_kernel : S.lam ∈ S.N := S.le₂ (lambda_mem_completion S)

variable {S}

noncomputable def residueComparisonMap (φ₀ : S.comparisonConstant →+* PowerSeries S.P) : K →+* PowerSeries S.P :=
  ((PowerSeries.rescale S.lam⁻¹ : PowerSeries S.P →+* PowerSeries S.P)).comp (φ₀.comp (canonicalElement S))

lemma coeff_mapRing (φ₀ : S.comparisonConstant →+* PowerSeries S.P) (g : K) (m : ℕ) :
    PowerSeries.coeff m (residueComparisonMap φ₀ g) = S.lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ (canonicalElement S g)) := by
  simp [residueComparisonMap, PowerSeries.coeff_rescale]

noncomputable def comparisonMap (φ₀ : S.comparisonConstant →+* PowerSeries S.P)
    (hfix : ∀ c : k, φ₀ ⟨_, scalar_mem_completion S c⟩ = PowerSeries.C (algebraMap k S.P c)) :
    K →ₐ[k] PowerSeries S.P :=
  { residueComparisonMap φ₀ with
    commutes' := fun c => by
      ext m
      have e : canonicalElement S (algebraMap k K c) = ⟨_, scalar_mem_completion S c⟩ := Subtype.ext (by simp [coe_eta])
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [coeff_mapRing, e, hfix, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

lemma map_apply (φ₀ : S.comparisonConstant →+* PowerSeries S.P) hfix (g : K) : comparisonMap φ₀ hfix g = residueComparisonMap φ₀ g := rfl

lemma norm_coeff_map (φ₀ : S.comparisonConstant →+* PowerSeries S.P) hfix (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (comparisonMap φ₀ hfix g)‖ * ‖S.lam‖ ^ m = ‖PowerSeries.coeff m (φ₀ (canonicalElement S g))‖ := by
  rw [map_apply, coeff_mapRing, norm_mul, norm_pow, norm_inv]
  have : ‖S.lam‖ ≠ 0 := norm_ne_zero_iff.2 S.lam_mem.2
  rw [← one_div, mul_right_comm, one_div_pow, one_div_mul_cancel (pow_ne_zero _ this), one_mul]

lemma arcPoint_map (φ₀ : S.comparisonConstant →+* PowerSeries S.P) hfix (b : S.P) (g : K) :
    arcPoint (comparisonMap φ₀ hfix) b g = eval (φ₀ (canonicalElement S g)) (b / S.lam) := by
  unfold arcPoint eval
  congr 1; ext m
  rw [map_apply, coeff_mapRing, div_pow]
  ring

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
