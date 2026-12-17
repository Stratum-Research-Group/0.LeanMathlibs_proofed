import Desingularization.WeakFactorization.ToricChartMonomials.TotalDegree
import Desingularization.WeakFactorization.MonomialIdealMembership.MembershipCriteria
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.ToricChartMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity Desingularization.WeakFactorization.MonomialIdealMembership

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

def parameterExponents {dd : ℕ} (g : Fin X.dim → ℤ) : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin dd → ℕ :=
  Sum.elim (fun i => (T.coordShifted i g).toNat) (Sum.elim (fun j => (T.unitShifted j g).toNat) (fun _ => 0))

theorem monomial_eq_unit_mul_parameters_pow (hC : GoodChart X) {dd : ℕ} (Y : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin dd → R)
    (hYx : ∀ i, (Y (.inl i) : K) = T.coordinate i) (hYu : ∀ j, (Y (.inr (.inl j)) : K) = T.unit j)
    (g : Fin X.dim → ℤ) (hw : X.weight g = 0) (hx : ∀ i, 0 ≤ T.coordShifted i g) (hu : ∀ j, 0 ≤ T.unitShifted j g) :
    ∃ c : K, _root_.Desingularization.LogRegularModels.IsUnitIn R c ∧ X.monomial g = c * ((monomial Y (parameterExponents T g) : R) : K) := by
  have hU := (hC.2.2 N sg R D T).2.2.1 g hw
  have hprod : ((monomial Y (parameterExponents T g) : R) : K) =
      (∏ i, T.coordinate i ^ (T.coordShifted i) g) * ∏ j, T.unit j ^ (T.unitShifted j) g := by
    simp only [monomial, parameterExponents, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, pow_zero,
      Finset.prod_const_one, mul_one]
    push_cast [hYx, hYu]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hx i)]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hu j)]
  refine ⟨_, hU, ?_⟩
  rw [hprod]
  have hP : ((∏ i, T.coordinate i ^ (T.coordShifted i) g) * ∏ j, T.unit j ^ (T.unitShifted j) g) ≠ 0 := by
    intro h0
    apply hU.2.1
    rw [h0, div_zero]
  exact (div_mul_cancel₀ _ hP).symm

theorem exists_generator_le_of_mem_span (hC : GoodChart X) (p : Fin X.dim → ℤ) (hw : X.weight p = 0) (hx : ∀ i, 0 ≤ T.coordShifted i p)
    (hu : ∀ j, 0 ≤ T.unitShifted j p) (Gs : Set (Fin X.dim → ℤ)) (hGw : ∀ g ∈ Gs, X.weight g = 0)
    (hGR : ∀ g ∈ Gs, X.monomial g ∈ R) (hmem : X.monomial p ∈ _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' Gs)) :
    ∃ g ∈ Gs, (∀ i, T.coordShifted i g ≤ T.coordShifted i p) ∧ ∀ j, T.unitShifted j g ≤ T.unitShifted j p := by
  classical
  obtain ⟨hreg, d, Y, hYx, hYu, hspan, hdim⟩ := exists_regular_parameters T hC
  have hP : IsPrimeCoordinateFamily Y :=
    ⟨fun S => RegularSystemOfParameters.isPrime_span_image Y (hspan hreg) hdim S,
     fun S t ht => RegularSystemOfParameters.notMem_span_image_of_notMem Y (hspan hreg) hdim (↑S) t
       (fun h => ht (Finset.mem_coe.mp h))⟩
  have hexp : ∀ g, X.monomial g ∈ R → X.weight g = 0 →
      (∀ i, 0 ≤ T.coordShifted i g) ∧ ∀ j, 0 ≤ T.unitShifted j g := by
    intro g hg hw'
    have h := ((hC.2.2 N sg R D T).2.2.2 g hw').mp hg
    obtain ⟨-, h1, h2⟩ := h
    exact ⟨h1, h2⟩
  have hmem' : X.monomial p ∈ Submodule.span R (X.monomial '' Gs) := hmem
  obtain ⟨S, hSsub, hSmem⟩ := Submodule.mem_span_finite_of_mem_span hmem'
  obtain ⟨G', hG'sub, rfl⟩ := Finset.subset_set_image_iff.mp hSsub
  rw [Finset.coe_image] at hSmem
  have hle : Submodule.span R (X.monomial '' (G' : Set (Fin X.dim → ℤ))) ≤
      Submodule.map (Algebra.linearMap R K)
        (monomialIdeal Y (G'.image (parameterExponents T (dd := d)))) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hgs := hG'sub hg
    obtain ⟨hx', hu'⟩ := hexp g (hGR g hgs) (hGw g hgs)
    obtain ⟨c, hc, hcg⟩ := monomial_eq_unit_mul_parameters_pow T hC Y hYx hYu g (hGw g hgs) hx' hu'
    refine ⟨⟨c, hc.1⟩ * monomial Y (parameterExponents T g),
      Ideal.mul_mem_left _ _ (monomial_mem_monomialIdeal Y (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hg))), ?_⟩
    change ((⟨c, hc.1⟩ * monomial Y (parameterExponents T g) : R) : K) = X.monomial g
    rw [hcg]
    rfl
  obtain ⟨r, hrI, hr⟩ := hle hSmem
  obtain ⟨c, hc, hcp⟩ := monomial_eq_unit_mul_parameters_pow T hC Y hYx hYu p hw hx hu
  have hmemI : monomial Y (parameterExponents T p) ∈
      monomialIdeal Y (G'.image (parameterExponents T (dd := d))) := by
    have heq : monomial Y (parameterExponents T p) = ⟨c⁻¹, hc.2.2⟩ * r := by
      apply Subtype.ext
      have hr' : (r : K) = X.monomial p := hr
      change ((monomial Y (parameterExponents T p) : R) : K) = c⁻¹ * (r : K)
      rw [hr', hcp, ← mul_assoc, inv_mul_cancel₀ hc.2.1, one_mul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ hrI
  obtain ⟨b, hbB, hble⟩ := exists_le_of_monomial_mem Y hP _ _ _ le_rfl hmemI
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hbB
  have hgs := hG'sub (Finset.mem_coe.mpr hg)
  obtain ⟨hx', hu'⟩ := hexp g (hGR g hgs) (hGw g hgs)
  refine ⟨g, hgs, fun i => ?_, fun j => ?_⟩
  · have h := hble (Sum.inl i)
    simp only [parameterExponents, Sum.elim_inl] at h
    have h1 := hx' i
    have h2 := hx i
    omega
  · have h := hble (Sum.inr (Sum.inl j))
    simp only [parameterExponents, Sum.elim_inl, Sum.elim_inr] at h
    have h1 := hu' j
    have h2 := hu j
    omega

end Desingularization.WeakFactorization.ToricChartMonomials
