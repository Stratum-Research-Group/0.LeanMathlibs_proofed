import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalizationOfAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem logCoord_mem {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) (i : Fin C₁.r) : C₁.x i ∈ C₁.R := by
  have : C₁.x i ∈ nonUnitsIn C₁.R := by rw [C₁.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  exact this.1

theorem prod_logCoord_mem {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) : ∏ i, C₁.x i ∈ C₁.R :=
  C₁.R.prod_mem fun i _ => logCoord_mem C₁ i

section
variable {K' : Type u} [Field K'] [Algebra k K']

theorem map_mem_of_isLocalizationOf_of_hasCenter {A R : Subalgebra k K} (hA : IsLocalizationOf A R) {η : SeminormPoint k K} {η' : SeminormPoint k K'} (i : K →ₐ[k] K')
    (hcen : η.HasCenterOn R) (hres : ∀ f, η.v f = η'.v (i f)) {S : Subalgebra k K'} (hS : η'.HasCenterOn S)
    (hAS : ∀ a ∈ A, i a ∈ S) : ∀ f ∈ R, i f ∈ S := by
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 f hf
  have h1 : η'.v (i b) = 1 := by rw [← hres]; exact apply_eq_one_of_isUnitIn hcen hbu
  have h2 := isUnitIn_of_valuation_eq_one hS (hAS b hb) h1
  rw [map_div₀, div_eq_mul_inv]
  exact S.mul_mem (hAS a ha) h2.2.2

theorem isMonomial_map_of_mem_monomials (hRS : RegularChartLogCoord k) {η' : SeminormPoint k K'} (C₁ : LogRegularLocalRing η') {R : Subalgebra k K} (i : K →ₐ[k] K')
    (hiR : ∀ f ∈ R, i f ∈ C₁.R) {p a : K} (hp : C₁.IsMonomial (i p)) (hpR : p ∈ R) (ha : a ∈ monomials (principalIdeal p) R) :
    C₁.IsMonomial (i a) := by
  have hiff := (hRS.mon C₁).2.1
  obtain ⟨haR, ha0, hsub⟩ := ha
  have hp1 : p ∈ radicalIn R {a} := hsub (Submodule.subset_span rfl)
  obtain ⟨n, hn⟩ := hp1.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hr' : p ^ n = (r : K) * a := by rw [← hr]; rfl
  have hmp := (hiff (i p) (hiR p hpR)).1 hp
  have hx1 : ∏ j, C₁.x j ∈ radicalIn C₁.R {i p} := hmp.2.2 (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hx1.2
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hN
  have hs' : (∏ j, C₁.x j) ^ N = (s : K') * i p := by rw [← hs]; rfl
  refine (hiff (i a) (hiR a haR)).2 ⟨hiR a haR, by simpa using ha0, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hy
  have ht' : y = (t : K') * ∏ j, C₁.x j := by rw [← ht]; rfl
  refine ⟨by rw [ht']; exact C₁.R.mul_mem t.2 (prod_logCoord_mem C₁), N * n, ?_⟩
  have e : y ^ (N * n) = ((t : K') ^ (N * n) * (s : K') ^ n * i (r : K)) * i a := by
    rw [ht', mul_pow, pow_mul (∏ j, C₁.x j), hs', mul_pow, ← map_pow, hr', map_mul]; ring
  rw [e]
  show _ ∈ (Submodule.span C₁.R {i a} : Set K')
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, C₁.R.mul_mem (C₁.R.mul_mem (C₁.R.pow_mem t.2 _) (C₁.R.pow_mem s.2 _)) (hiR _ r.2)⟩, rfl⟩

end

section
variable {S : Subalgebra k K} {τ : PowerSeriesHom k K σ}

theorem isUnitMultiple_mul {x y : K} (hx : IsUnitMultiple (S : Set K) τ x) (hy : IsUnitMultiple (S : Set K) τ y) :
    IsUnitMultiple (S : Set K) τ (x * y) := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  obtain ⟨u', hu', hu1', hux'⟩ := hy
  exact ⟨u * u', hasCoeffsIn_mul hu hu', by rw [map_mul, hu1, hu1', one_mul],
    by rw [map_mul, hux, hux', map_mul]; ring⟩

theorem isUnitMultiple_one : IsUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem, map_one _,
    by rw [map_one, map_one, one_mul]⟩

theorem isUnitMultiple_inv (hSA : PowerSeriesMapProperties k) {x : K} (hx0 : x ≠ 0) (hx : IsUnitMultiple (S : Set K) τ x) :
    IsUnitMultiple (S : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  have hU : IsUnitIn S (constantCoeff u) := by rw [hu1]; exact isUnitIn_one S
  obtain ⟨hui, huu⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hui, ?_, ?_⟩
  · have := congrArg constantCoeff huu
    rw [map_mul, hu1, one_mul, map_one] at this
    exact this
  · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h2 : τ x * (C x⁻¹ * u⁻¹) = 1 := by
      rw [hux, show C x * u * (C x⁻¹ * u⁻¹) = C (x * x⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hx0, huu, map_one, one_mul]
    calc τ x⁻¹ = τ x⁻¹ * (τ x * (C x⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = (τ x * τ x⁻¹) * (C x⁻¹ * u⁻¹) := by ring
      _ = C x⁻¹ * u⁻¹ := by rw [h1, one_mul]

theorem isUnitMultiple_pow {x : K} (hx : IsUnitMultiple (S : Set K) τ x) (n : ℕ) : IsUnitMultiple (S : Set K) τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitMultiple_one
  | succ n ih => rw [pow_succ]; exact isUnitMultiple_mul ih hx

theorem isUnitMultiple_zpow (hSA : PowerSeriesMapProperties k) {x : K} (hx0 : x ≠ 0) (hx : IsUnitMultiple (S : Set K) τ x) (n : ℤ) :
    IsUnitMultiple (S : Set K) τ (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitMultiple_pow hx m
  · rw [zpow_neg, zpow_natCast]; exact isUnitMultiple_inv hSA (pow_ne_zero _ hx0) (isUnitMultiple_pow hx m)

theorem isUnitMultiple_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitMultiple (S : Set K) τ (f i)) :
    IsUnitMultiple (S : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMultiple_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMultiple_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitMultiple_mono {S' : Subalgebra k K} (hSS : S ≤ S') {x : K} (hx : IsUnitMultiple (S : Set K) τ x) :
    IsUnitMultiple (S' : Set K) τ x := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  exact ⟨u, fun d => hSS (hu d), hu1, hux⟩

theorem hasCoeffsIn_of_isUnitMultiple {x : K} (hxS : x ∈ S) (hx : IsUnitMultiple (S : Set K) τ x) :
    HasCoeffsIn (S : Set K) (τ x) := by
  obtain ⟨u, hu, -, hux⟩ := hx
  intro d
  rw [hux, coeff_C_mul]
  exact S.mul_mem hxS (hu d)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
