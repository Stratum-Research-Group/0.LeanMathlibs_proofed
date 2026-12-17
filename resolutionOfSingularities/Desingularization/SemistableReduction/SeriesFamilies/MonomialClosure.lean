import Desingularization.SemistableReduction.SeriesFamilies.RestrictionMapRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_mono {S T : Set K} (h : S ⊆ T) {σ : Type} {P : MvPowerSeries σ K} (hP : HasCoeffsIn S P) : HasCoeffsIn T P :=
  fun d => h (hP d)

theorem pull_subset (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π)
    {z : Subalgebra k K} : Desingularization.LogRegularModels.pullback X π z ⊆ z := by
  apply spanIn_subset
  rintro f ⟨R, hR, hdom, hf⟩
  exact hdom.1 (apply_subset_of_isIdealSheaf hB hV hX hπ hR hf)

theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ Desingularization.LogRegularModels.monomials π R) (hb : b ∈ Desingularization.LogRegularModels.monomials π R) :
    a * b ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, p, hp⟩ := ha.2.2 hf
  obtain ⟨-, q, hq⟩ := hb.2.2 hf
  refine ⟨hfR, p + q, mem_spanIn_singleton_iff.2 ?_⟩
  obtain ⟨s, hs, es⟩ := mem_spanIn_singleton_iff.1 hp
  obtain ⟨t, ht, et⟩ := mem_spanIn_singleton_iff.1 hq
  exact ⟨s * t, R.mul_mem hs ht, by rw [pow_add, es, et]; ring⟩

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff.2 ⟨f, h hf, by ring⟩⟩⟩

theorem pow_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) {a : K} (ha : a ∈ Desingularization.LogRegularModels.monomials π R) (n : ℕ) :
    a ^ n ∈ Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih ha

theorem prod_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) {ι : Type*} (s : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ s, a i ∈ Desingularization.LogRegularModels.monomials π R) : ∏ i ∈ s, a i ∈ Desingularization.LogRegularModels.monomials π R :=
  Finset.prod_induction _ (fun x => x ∈ Desingularization.LogRegularModels.monomials π R) (fun _ _ => mul_mem_monomials) (one_mem_monomials h) ha

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K')

theorem map_inv_of_isUnitIn {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn ξ x) : ρ ⟨x⁻¹, hx.2.2⟩ = (ρ ⟨x, hx.1⟩)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, show (⟨x⁻¹, hx.2.2⟩ * ⟨x, hx.1⟩ : ξ) = 1 from Subtype.ext (inv_mul_cancel₀ hx.2.1), map_one]

theorem map_ne_zero_of_isUnitIn (hres : IsResidueMap ξ ρ) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn ξ x) : ρ ⟨x, hx.1⟩ ≠ 0 :=
  fun h => ((hres.2 _).1 h) hx

theorem isUnitIn_of_residueImage_le {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : residueImage ρ R ≤ R') {y : K'} (hy : Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) y) :
    Desingularization.LogRegularModels.IsUnitIn R' y := ⟨hle hy.1, hy.2.1, hle hy.2.2⟩

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

theorem C_inv_mul_mul_mul_eq_of_eq_mul (T : K →ₐ[k] MvPowerSeries σ K) {a b x UN UD : K} (hb : b ≠ 0) (hx : a = x * b) :
    C a⁻¹ * T a * T UN * T UD = C x⁻¹ * T x * (C b⁻¹ * T b * T UD) * T UN := by
  subst hx
  rw [mul_inv, map_mul, map_mul]
  ring

theorem C_inv_mul_eq_of_mul_eq_C_inv_mul (T' : K' →ₐ[k] MvPowerSeries σ' K') {gM y uN uD : K'} {Pn Pd : MvPowerSeries σ' K'}
    (h : Pn * T' uD = C y⁻¹ * T' y * Pd * T' uN) :
    C (gM * y)⁻¹ * T' (gM * y * uN) * Pd = C gM⁻¹ * T' (gM * uD) * Pn := by
  rw [mul_inv, map_mul, map_mul, map_mul, map_mul]
  linear_combination (-(C gM⁻¹ * T' gM)) * h

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
