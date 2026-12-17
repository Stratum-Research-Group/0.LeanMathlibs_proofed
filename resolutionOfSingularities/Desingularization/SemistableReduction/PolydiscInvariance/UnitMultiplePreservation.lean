import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem monomialCoord_mem {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) (i : Fin C₁.r) : C₁.x i ∈ C₁.R := by
  have h : C₁.x i ∈ Desingularization.LogRegularModels.nonUnits C₁.R := by
    rw [C₁.maxl]
    exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  exact h.1

theorem prod_monomialCoord_mem {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) : ∏ i, C₁.x i ∈ C₁.R :=
  C₁.R.prod_mem fun i _ => monomialCoord_mem C₁ i

theorem isUnitIn_monomialCoord {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) {S : Subalgebra k K} (hS : C₁.R ≤ S) {p : K} (hpS : Desingularization.LogRegularModels.IsUnitIn S p)
    (hp : p / ∏ i, C₁.x i ∈ C₁.R) (i : Fin C₁.r) : Desingularization.LogRegularModels.IsUnitIn S (C₁.x i) := by
  classical
  have hne : ∀ j, C₁.x j ≠ 0 := C₁.x_ne
  have hP : ∏ j, C₁.x j = C₁.x i * ∏ j ∈ Finset.univ.erase i, C₁.x j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hE : ∏ j ∈ Finset.univ.erase i, C₁.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hne j
  refine ⟨hS (monomialCoord_mem C₁ i), hne i, ?_⟩
  have e : (C₁.x i)⁻¹ = (∏ j ∈ Finset.univ.erase i, C₁.x j) * (p / ∏ j, C₁.x j) * p⁻¹ := by
    rw [hP]; field_simp [hpS.2.1, hne i, hE]
  rw [e]
  exact S.mul_mem (S.mul_mem (hS (C₁.R.prod_mem fun j _ => monomialCoord_mem C₁ j)) (hS hp)) hpS.2.2

section
variable {K' : Type u} [Field K'] [Algebra k K']

theorem map_mem_of_isLocalizationOf_hasCenter {A R : Subalgebra k K} (hA : IsLocalizationOf A R) {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (i : K →ₐ[k] K')
    (hcen : η.HasCenter R) (hres : ∀ f, η.v f = η'.v (i f)) {S : Subalgebra k K'} (hS : η'.HasCenter S)
    (hAS : ∀ a ∈ A, i a ∈ S) : ∀ f ∈ R, i f ∈ S := by
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 f hf
  have h1 : η'.v (i b) = 1 := by rw [← hres]; exact toFun_eq_one_of_isUnitIn hcen hbu
  have h2 := isUnitIn_of_toFun_eq_one hS (hAS b hb) h1
  rw [map_div₀, div_eq_mul_inv]
  exact S.mul_mem (hAS a ha) h2.2.2

theorem isMonomial_map_of_mem_monomials (hRS : RegularChartLogCoordCorrespondence k) {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C₁ : LogCoordinateSystem η') {R : Subalgebra k K} (i : K →ₐ[k] K')
    (hiR : ∀ f ∈ R, i f ∈ C₁.R) {p a : K} (hp : C₁.IsMonomial (i p)) (hpR : p ∈ R) (ha : a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R) :
    C₁.IsMonomial (i a) := by
  have hiff := (hRS.mon C₁).2.1
  obtain ⟨haR, ha0, hsub⟩ := ha
  have hp1 : p ∈ Desingularization.LogRegularModels.radical R {a} := hsub (Submodule.subset_span rfl)
  obtain ⟨n, hn⟩ := hp1.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hr' : p ^ n = (r : K) * a := by rw [← hr]; rfl
  have hmp := (hiff (i p) (hiR p hpR)).1 hp
  have hx1 : ∏ j, C₁.x j ∈ Desingularization.LogRegularModels.radical C₁.R {i p} := hmp.2.2 (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hx1.2
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hN
  have hs' : (∏ j, C₁.x j) ^ N = (s : K') * i p := by rw [← hs]; rfl
  refine (hiff (i a) (hiR a haR)).2 ⟨hiR a haR, by simpa using ha0, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hy
  have ht' : y = (t : K') * ∏ j, C₁.x j := by rw [← ht]; rfl
  refine ⟨by rw [ht']; exact C₁.R.mul_mem t.2 (prod_monomialCoord_mem C₁), N * n, ?_⟩
  have e : y ^ (N * n) = ((t : K') ^ (N * n) * (s : K') ^ n * i (r : K)) * i a := by
    rw [ht', mul_pow, pow_mul (∏ j, C₁.x j), hs', mul_pow, ← map_pow, hr', map_mul]; ring
  rw [e]
  show _ ∈ (Submodule.span C₁.R {i a} : Set K')
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, C₁.R.mul_mem (C₁.R.mul_mem (C₁.R.pow_mem t.2 _) (C₁.R.pow_mem s.2 _)) (hiR _ r.2)⟩, rfl⟩

end

section
variable {S : Subalgebra k K} {τ : SeriesAlgHom k K σ}

theorem mapsToUnitMultiple_mul {x y : K} (hx : MapsToUnitMultiple (S : Set K) τ x) (hy : MapsToUnitMultiple (S : Set K) τ y) :
    MapsToUnitMultiple (S : Set K) τ (x * y) := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  obtain ⟨u', hu', hu1', hux'⟩ := hy
  exact ⟨u * u', hasCoeffsIn_mul hu hu', by rw [map_mul, hu1, hu1', one_mul],
    by rw [map_mul, hux, hux', map_mul]; ring⟩

theorem mapsToUnitMultiple_one : MapsToUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem, map_one _,
    by rw [map_one, map_one, one_mul]⟩

theorem mapsToUnitMultiple_inv (hSA : CoeffSpanProperties k) {x : K} (hx0 : x ≠ 0) (hx : MapsToUnitMultiple (S : Set K) τ x) :
    MapsToUnitMultiple (S : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  have hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff u) := by rw [hu1]; exact isUnitIn_one S
  obtain ⟨hui, huu⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hui, ?_, ?_⟩
  · have h := congrArg constantCoeff huu
    rw [map_mul, hu1, one_mul, map_one] at h
    exact h
  · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h2 : τ x * (C x⁻¹ * u⁻¹) = 1 := by
      rw [hux, show C x * u * (C x⁻¹ * u⁻¹) = C (x * x⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hx0, huu, map_one, one_mul]
    calc τ x⁻¹ = τ x⁻¹ * (τ x * (C x⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = (τ x * τ x⁻¹) * (C x⁻¹ * u⁻¹) := by ring
      _ = C x⁻¹ * u⁻¹ := by rw [h1, one_mul]

theorem mapsToUnitMultiple_pow {x : K} (hx : MapsToUnitMultiple (S : Set K) τ x) (n : ℕ) : MapsToUnitMultiple (S : Set K) τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsToUnitMultiple_one
  | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih hx

theorem mapsToUnitMultiple_zpow (hSA : CoeffSpanProperties k) {x : K} (hx0 : x ≠ 0) (hx : MapsToUnitMultiple (S : Set K) τ x) (n : ℤ) :
    MapsToUnitMultiple (S : Set K) τ (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact mapsToUnitMultiple_pow hx m
  · rw [zpow_neg, zpow_natCast]; exact mapsToUnitMultiple_inv hSA (pow_ne_zero _ hx0) (mapsToUnitMultiple_pow hx m)

theorem mapsToUnitMultiple_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, MapsToUnitMultiple (S : Set K) τ (f i)) :
    MapsToUnitMultiple (S : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact mapsToUnitMultiple_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mapsToUnitMultiple_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mapsToUnitMultiple_mono {S' : Subalgebra k K} (hSS : S ≤ S') {x : K} (hx : MapsToUnitMultiple (S : Set K) τ x) :
    MapsToUnitMultiple (S' : Set K) τ x := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  exact ⟨u, fun d => hSS (hu d), hu1, hux⟩

theorem hasCoeffsIn_of_mapsToUnitMultiple {x : K} (hxS : x ∈ S) (hx : MapsToUnitMultiple (S : Set K) τ x) :
    HasCoeffsIn (S : Set K) (τ x) := by
  obtain ⟨u, hu, -, hux⟩ := hx
  intro d
  rw [hux, coeff_C_mul]
  exact S.mul_mem hxS (hu d)

end
end Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
