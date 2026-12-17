import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionCons
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_ring_of_mem_spec (hB : SpecLocalizationProperties vk) {R A : Subalgebra vk.integer K} (hRA : R ∈ spec A) {i : K →ₐ[k] K'} {η₁ : SeminormPoint vk K}
    {η₁' : SeminormPoint vk K'} (C0 : FramedSemistableRing η₁') (hcen : η₁.HasCenter R) (hres : ∀ f, η₁'.v (i f) = η₁.v f)
    (hA : ∀ a ∈ A, i a ∈ C0.R) : ∀ f ∈ R, i f ∈ C0.R := by
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 f hf
  have h1 : η₁'.v (i b) = 1 := by
    rw [hres]
    exact ExtensionFixing.toFun_eq_one_of_isUnitIn hcen hbu
  have hu := ExtensionFixing.isUnitIn_of_toFun_eq_one C0.cen (hA b hb) h1
  rw [map_div₀, div_eq_mul_inv]
  exact C0.R.mul_mem (hA a ha) hu.2.2

theorem isMonomial_map_of_mem_monomials (hR : SemistableChartLogCoordinates vk) {R : Subalgebra vk.integer K} {p a : K} (ha : a ∈ monomials (principalIdeal p) R) {i : K →ₐ[k] K'}
    {w : SeminormPoint vk K'} (C0 : FramedSemistableRing w) (hiR : ∀ f ∈ R, i f ∈ C0.R) (hp : C0.IsMonomial (i p)) (hpR : p ∈ R) : C0.IsMonomial (i a) := by
  obtain ⟨haR, ha0, hsub⟩ := ha
  obtain ⟨-, n, hn⟩ := hsub (Submodule.subset_span rfl : p ∈ principalIdeal p R)
  obtain ⟨r, hr, he⟩ := mem_span_singleton.1 hn
  refine isMonomial_of_dvd_pow hR C0 (f := i p) (r := i r) (n := n) hp (hiR p hpR) (hiR a haR)
    ((map_ne_zero_iff _ i.toRingHom.injective).2 ha0) (hiR r hr) ?_
  rw [← map_pow, he, map_mul]

theorem isMonomial_of_eq_div_mul_prod (hR : SemistableChartLogCoordinates vk) {R : Subalgebra vk.integer K} {p : K} {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} {E : Set K'}
    (hEform : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    {w : SeminormPoint vk K'} (C0 : FramedSemistableRing w) (hiR : ∀ f ∈ R, i f ∈ C0.R) (hp : C0.IsMonomial (i p)) (hpR : p ∈ R)
    (hv : ∀ b, C0.IsMonomial (v b)) : ∀ e ∈ E, C0.IsMonomial e := by
  intro e he
  obtain ⟨a, ha, b, hb, n, rfl⟩ := hEform e he
  exact MonomialDenominators.isMonomial_mul hR C0 (MonomialDenominators.isMonomial_div hR C0 (isMonomial_map_of_mem_monomials hR ha C0 hiR hp hpR)
    (isMonomial_map_of_mem_monomials hR hb C0 hiR hp hpR)) (MonomialDenominators.isMonomial_prod_zpow hR C0 _ _ _ fun t _ => hv t)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
