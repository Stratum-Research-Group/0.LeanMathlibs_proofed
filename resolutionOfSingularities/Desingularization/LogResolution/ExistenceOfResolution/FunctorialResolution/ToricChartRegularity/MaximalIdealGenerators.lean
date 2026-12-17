import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CharacteristicZeroCase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.MaximalIdealGenerators
open scoped BigOperators
open IsLocalRing

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_zero {r : ℕ} (e : Fin r → Kˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (-a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)⁻¹ := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add e a (-a)
  rw [add_neg_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_sum_nsmul {r : ℕ} {ι : Type*} (e : Fin r → Kˣ) (s : Finset ι) (n : ι → ℕ) (v : ι → Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ i ∈ s, n i • v i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (v i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_nsmul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | succ n ih =>
    rw [pow_succ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul (hx j (Finset.mem_insert_self j s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_of_mem_of_not_mem_nonunits {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x := by
  by_contra h'
  exact h ⟨hx, h'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_of_mul_left {R : Subalgebra k K} {x y : K} (hxy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x := by
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.2.1
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.2.1
  have key : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  exact ⟨hx, hx0, by rw [key]; exact R.mul_mem hy hxy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.mem_span_range_of_mem_span_coe {R : Subalgebra k K} {ι : Type*} (f : ι → R) (x : R)
    (hx : (x : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Set.range fun i => ((f i : R) : K))) : x ∈ Ideal.span (Set.range f) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hx
  have hr : (Set.range fun i => ((f i : R) : K)) = (Algebra.linearMap R K) '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [SetLike.mem_coe, hr, ← Submodule.map_span] at hx
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
  have hyx' : y = x := Subtype.ext hyx
  rw [← hyx']
  exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.span_range_eq_maximalIdeal [FaithfulSMul k K] {R : Subalgebra k K} [IsLocalRing R] {ι : Type*} (f : ι → R)
    (h1 : ∀ i, ((f i : R) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R)
    (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Set.range fun i => ((f i : R) : K))) :
    Ideal.span (Set.range f) = maximalIdeal R := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (h1 i).2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (f i)).2 hu)
  · intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.mem_span_range_of_mem_span_coe f x
    exact h2 ⟨x.2, fun h => hx ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit x).1 h)⟩
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isRegularLocalRing_of_card_generators_le {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {ι : Type*} [Fintype ι]
    (f : ι → B) (hspan : Ideal.span (Set.range f) = maximalIdeal B) (n : ℕ) (hn : Fintype.card ι ≤ n)
    (hdim : ringKrullDim B = (n : WithBot ℕ∞)) : IsRegularLocalRing B := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 : (maximalIdeal B).spanFinrank ≤ n := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hn
  rw [hdim]
  exact_mod_cast h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.localRing_noetherian_of_toric_chart (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) :
    IsLocalRing R ∧ IsNoetherianRing R := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR).1, ?_⟩
  have hP : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c T.toric.1
  have hS : IsNoetherianRing T.S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S
  have hmem : ∀ x, T.σ x ∈ A := fun x => by
    show T.σ x ∈ (A : Set K)
    rw [← T.range]
    exact ⟨x, rfl⟩
  let σ' : T.S →+* A := T.σ.codRestrict A.toSubsemiring hmem
  have hsurj : Function.Surjective σ' := by
    intro a
    have ha : (a : K) ∈ Set.range T.σ := by rw [T.range]; exact a.2
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, Subtype.ext hx⟩
  have hA : IsNoetherianRing A := isNoetherianRing_of_surjective T.S A σ' hsurj
  obtain ⟨P, hP, rfl⟩ := hR
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P)).toRingHom.toAlgebra
  have hL : IsLocalization P.primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P)
  exact IsLocalization.isNoetherianRing P.primeCompl _ hA

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.MaximalIdealGenerators
